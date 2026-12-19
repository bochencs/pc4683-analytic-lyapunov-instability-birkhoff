# An unstable analytic elliptic equilibrium with linear Birkhoff normal form

**Theorem.** For every integer \(d\ge 3\) there is an autonomous real-analytic Hamiltonian germ in \(d\) degrees of freedom at a Lyapunov unstable elliptic equilibrium whose frequencies are rationally independent and of both signs. Its Birkhoff normal form equals its quadratic part.

We construct the example first in two degrees of freedom, with frequencies \((1,-\alpha)\) for a specially chosen irrational \(\alpha\). The construction uses the idea of varying the complex structure in approximation by conjugation, as in P. Berger's [*Analytic pseudo-rotations II*](https://arxiv.org/abs/2402.15303). We allow the symplectic form on the real slice to vary along with the complex structure.

At a rational frequency ratio, the zero energy level contains an entire ray in the positive action quadrant. We deform one torus so that two of its phases lie near opposite ends of a long segment of that ray. The deformation preserves the old energy on the whole complex domain, including the region where a smooth cutoff removes the polar singularities. A small change of frequency then makes an orbit travel between those phases. Each stage leaves a neighborhood of the equilibrium in the original coordinates unchanged except for the new quadratic coefficients. By controlling the Hamiltonian and both geometric structures, we retain the escapes in a smooth limit with quadratic Taylor series. Local complex coordinates for the limit give the required analytic realization.

Throughout, \(\iota_{X_H}\Omega=dH\). All smooth convergence of functions or tensors on compact sets below means uniform convergence of their derivatives of each fixed finite order.

## 1. Polar coordinates and the quantities to be controlled

In real coordinates \((x_j,y_j)_{j=1,2}\), write
\[
 I_j=(x_j^2+y_j^2)/2,\qquad
 \Omega_0=\sum_j dx_j\wedge dy_j,\qquad
 D=\{0\le I_1,I_2\le 1\}\subset\mathbb R^4 .
\]
Use the same polynomials and form on the complexification, with standard complex structure \(J_0\), and fix the compact set
\[
 K=\{(x_j,y_j)_{j=1,2}\in\mathbb C^4:
             |x_j|^2+|y_j|^2\le 4\text{ for both }j\}.
\]
The real set \(D\) is contained in its interior. Off the divisor \(Z=\{I_1 I_2=0\}\), take the polar map \(\Pi=(\theta,I)\) to
\[
 X=(\mathbb C/\pi\mathbb Z)^2\times\mathbb C^2,\qquad
 \theta_j=\frac{1}{2i}\log\frac{x_j-i y_j}{x_j+i y_j}\pmod\pi .
\]
This is single valued. Direct differentiation gives \(d\theta_j=(y_jdx_j-x_jdy_j)/(2I_j)\), hence
\[
 \Pi^*\sigma=\Omega_0,\qquad \sigma=\sum_j d\theta_j\wedge dI_j .
\]
In particular \(\Pi\) is locally biholomorphic. It intertwines ordinary complex conjugations, denoted by \(\tau\) in the source. On the real slice we also use the full angular cover with angles modulo \(2\pi\), so that
\(x_j=\sqrt{2I_j}\cos\theta_j,\ y_j=-\sqrt{2I_j}\sin\theta_j\).
Every cylinder map below is given on the universal cover by adding a displacement periodic with period \(\pi\) in each angle. Thus it acts on both angular covers without a choice of branch.

Set
\[
 P(I)=I_1 I_2(1-I_1)(1-I_2),\qquad
 E_\beta(\theta,I)=I_1-\beta I_2 .
\]
We use smooth maps \(g:X\to X\) commuting with conjugation, of the indicated periodic displacement form, initially the identity. Each is the identity (with zero displacement) on some \(|P(I)|<\eta_g\), with \(\eta_g>0\). On the full real cover it restricts to a diffeomorphism of
\[
 B=(\mathbb R/2\pi\mathbb Z)^2\times[0,1]^2
\]
and so induces a smooth diffeomorphism \(G:D\to D\) in real Cartesian coordinates, extended by the identity near the axes. We require \(g\circ\Pi\) to be a smooth local diffeomorphism near every point of \(K\setminus Z\). No global inverse on the complexification is needed.

Write \(J_X\) for the standard complex structure of \(X\), and put
\[
 J_g=(g\circ\Pi)^*J_X,\qquad \Omega_g=(g\circ\Pi)^*\sigma,\qquad
 H_{g,\beta}=E_\beta\circ g\circ\Pi .                         \tag{1}
\]
Here pullback of a complex structure by \(f\) means \((Df)^{-1}J_X Df\) on the underlying real tangent bundles. Near \(Z\) these three objects agree off \(Z\) with \(J_0,\Omega_0,I_1-\beta I_2\), respectively. They therefore extend smoothly to a neighborhood of \(K\). In the structure \(J_g\) the form and function are holomorphic by construction, since local coordinates are supplied by the map in (1) or by the original coordinates near \(Z\). The form is closed. Conjugation is antiholomorphic and takes the form and function to their complex conjugates for real \(\beta\).

On \(D\) the restricted pair is exactly
\[
 (\Omega_g,H_{g,\beta})|_D = G^*(\Omega_0,I_1-\beta I_2).
                                                               \tag{2}
\]
In particular the real flow on \(D\) is conjugate by \(G\) to the angle translation of velocity \((1,-\beta)\), including the usual interpretation as rotations on the axes.

## 2. A resonant change of variables

Fix a map \(g\) as above, a rational \(\alpha=p/q\) with \(1/4<\alpha<1/2\) and \(p,q\) positive integers. Let
\[
 v=(\alpha,1),\qquad \phi=2(p\theta_1+q\theta_2).
\]
For any \(0<a<b<1\), integer \(r\ge 0\) and \(\epsilon>0\), we construct a map \(h\) such that \(g'=h\circ g\) has all the required properties and
\[
 E_\alpha\circ h=E_\alpha,\qquad
 \big\|(J_{g'}-J_g,\Omega_{g'}-\Omega_g)\big\|_{C^r(K)}<\epsilon.
                                                               \tag{3}
\]
For the same \(h\), the real inverse image of \((\theta,av)\) in \(B\) has distance less than \(\epsilon\) from
\[
  (\theta,av)\quad\text{if }\phi=0\pmod {2\pi},\qquad
  (\theta,bv)\quad\text{if }\phi=\pi/2\pmod {2\pi}.             \tag{4}
\]
All endpoint estimates are uniform in the angles satisfying the indicated condition.

### A polynomial which separates two regions

The segment \(R=\{tv:a\le t\le b\}\) lies inside the action square, with \(0<P<1\) on it. Choose an integer \(M\) so large that \((1-P)^M<1/16\) everywhere on \(R\). Put
\[
 u(s)=1-(1-s)^M,\qquad w(z)=3z^2-2z^3,\qquad
 F_m(I)=\frac{\pi I_2}{2q}\,w^{\circ m}(u(P(I))) .
\]
For \(|z|\le1/8\), \(|w(z)|\le(3+2/8)|z|^2\le |z|/2\), and \(w(1-z)=1-w(z)\). Thus there is a fixed complex neighborhood of \(R\) on which \(F_m\) tends to \(\pi I_2/(2q)\) locally uniformly. Choose \(\delta>0\) small enough that
\[
 \min_R P>8\delta,\qquad |u(s)|<1/8\quad (|s|\le 5\delta).
\]
On the open region \(|P|<5\delta\), \(F_m\) tends to zero locally uniformly. Both assertions hold with all derivatives on compact subsets by the Cauchy estimates.

### The two shears

For a positive integer \(N\) to be fixed, let \(c=(b-a)/(2N)\) and define the two shears
\[
 S_c(\theta,I)=(\theta,I+c v\sin\phi),\qquad
 T_m(\theta,I)=(\theta+\nabla F_m(I),I).
\]
Form their commutator \(C_m=T_m^{-1}S_{-c}T_m S_c\), with factors acting from right to left. All maps here are holomorphic automorphisms on \(X\), real on real arguments. They preserve \(\sigma\) since the derivatives of the shearing displacements in their respective variables are symmetric matrices, using \(v=(p,q)/q\). Their action displacements are parallel to \(v\), so they preserve \(E_\alpha\) identically.

On the segment replace \(T_m\) for the moment by the translation \(T_*\) through \((0,\pi/(2q))\) in the angles. It adds \(\pi\) to \(\phi\). The corresponding \(C_*\) fixes the angles and translates \(I\) by \(2cv\sin\phi\). Starting at \(av\) and either phase in (4), the actions at **all intermediate steps** of \(C_*^N\) belong to \(R\). This includes the half steps of length \(c\) at phase \(\pi/2\). Consequently, for every fixed \(N\), finite composition and the convergence near \(R\) show that \(C_m^N\) has the limits in (4) as \(m\) increases. The convergence is uniform by compactness of the two sets of initial angles.

### Controlling the change at all complex polar singularities

Let \(\eta>0\) be smaller than both \(\eta_g\) and \(\delta\). Work on a compact subset \(A\) of \(X\) containing in its interior both the image of \(B\) modulo \(\pi\) and
\[
 g\circ\Pi\bigl(\{z\in K: |P(I(z))|\ge\eta\}\bigr).
\]
This last image is compact since the source misses \(Z\). On \(|P(I(z))|<\eta\) the old map \(g\) is the identity and the new map will also be the identity. This order of choices gives a bounded complex angle range for the remaining estimates, even though no global bound on \(\operatorname{Im}\theta\) is available near \(Z\).

Choose \(N\) sufficiently large that on \(A\cap\{|P|\le 3\delta\}\) each \(S_{\pm c}\) changes \(P\) by less than \(\delta/2\) in absolute value. This is possible by compactness and \(c\to 0\) with increasing \(N\). Hold \(N\) fixed. On this compact set the maps
\[
 f_m=C_m^{-N}
\]
tend smoothly to the identity, including convergence of the lifted displacements to zero. Indeed, each inverse commutator is \(S_{-c}T_m^{-1}S_c T_m\). With the twists replaced by the identity the intermediate points lie in \(|P|\le 7\delta/2\), and each full step returns to the starting point. The union of these limiting intermediate images is compact in \(|P|<5\delta\). On a compact neighborhood there the twists and inverse twists tend smoothly to the identity. Induction over the fixed finite list of factors gives the assertion by the chain rule. This estimate imposes no size condition on \(f_m\) away from the indicated part of \(A\).

Take a smooth real cutoff \(\chi(I)\) depending only on \(|P(I)|^2\), equal to zero for \(|P|\le\delta\) and one for \(|P|\ge 2\delta\), with values in \([0,1]\). Define, in lifted coordinates,
\[
 h_m(z)=z+\chi(I)\big(f_m(z)-z\big),\qquad z=(\theta,I).
                                                               \tag{5}
\]
The displacement is periodic and respects conjugation. The action displacement is still parallel to \(v\), which proves the first equality in (3) on all of \(X\). On \(A\cap\{|P|\le 2\delta\}\), \(h_m\) tends smoothly to the identity. In particular it is locally invertible there for large \(m\). Elsewhere on \(A\) it is locally invertible because it agrees with \(f_m\) on the open set \(|P|>2\delta\). Thus, on \(A\),
\[
 h_m^*J_X\longrightarrow J_X,\qquad h_m^*\sigma\longrightarrow\sigma
                                                               \tag{6}
\]
smoothly. On \(|P|>2\delta\) these equalities hold exactly for every \(m\). On the rest they follow by smooth convergence, including convergence of inverse derivative matrices. Pulling (6) back by the **fixed** \(g\circ\Pi\) on \(|P(I(z))|\ge\eta\) proves the closeness in (3), since on the complementary region nothing changes. The composition is again the identity near \(P=0\) and gives the required local diffeomorphisms near \(K\setminus Z\).

On the real full angular cover, \(h_m\) is a local diffeomorphism throughout \(B\) for large \(m\). Indeed its differential preserves real tangent vectors and is invertible there. It is the identity on a neighborhood of the boundary. Extend this real restriction by the identity outside \(B\) on the real torus times \(\mathbb R^2\). The result is a proper local diffeomorphism, hence a diffeomorphism. To see this directly, each fiber is discrete and compact, hence finite. Local inverses around the fiber account for all preimages of sufficiently nearby points, since a sequence of further preimages would have a convergent subsequence by properness. The cardinality is therefore constant on the connected target and equals one far outside \(B\). In particular \(B\) maps onto itself.

For the initial data in (4), \(C_m^N(\theta,av)\) lies in the interior of \(B\) with \(P>2\delta\) for all large \(m\), by the endpoint convergence proved above. At this output \(h_m=f_m\), so applying \(h_m\) recovers \((\theta,av)\) exactly. This proves (4) for \(h=h_m\) and finishes the construction of the resonant change.

## 3. The sequence of Hamiltonians and the escaping trajectories

Start with \(g_0\) the identity and any rational \(\alpha_0\in(1/4,1/2)\). At stage \(n\) abbreviate the three objects in (1) by
\[
 U_n=(J_n,\Omega_n,H_n)=(J_{g_n},\Omega_{g_n},H_{g_n,\alpha_n}) .
\]
We show that, given \(U_n\), the next stage can be made arbitrarily close in any finite \(C^r(K)\) norm while producing one more escape from near the origin.

Write \(\alpha_n=p/q\) and use the notation of Section 2. Choose \(a>0\) sufficiently small and \(b<1\) sufficiently close to one that \(g_n\) is the identity on neighborhoods of both action tori \(av,bv\), with \(0<a<b<1\). In Cartesian coordinates the norm on the first torus is \(\sqrt{2a(1+\alpha_n)}\), which we take less than \(2^{-n-3}\), and the norm on the second is greater than \(1\). Choose \(h\) by (3)–(4) and set \(g_{n+1}=h\circ g_n\). In (4) take the errors small enough that after applying \(g_n^{-1}\) on \(B\) and converting to Cartesian coordinates the respective norms are less than \(2^{-n-2}\) and greater than \(1\). These are open conditions on compact sets. Equation (3) gives the requested control of the first two components of \(U_{n+1}\).

At this point \(\alpha_{n+1}\) is still free. The exact identity on the complex domain is
\[
 H_{n+1}-H_n=(\alpha_n-\alpha_{n+1})\,
                    I_2\circ g_{n+1}\circ\Pi ,                 \tag{7}
\]
where \(I_2\) on the right denotes projection onto the second action, and the composition extends by \(I_2\) near \(Z\). The factor multiplying the frequency difference is now a fixed smooth function near \(K\). Thus one can make the difference arbitrarily small in \(C^r(K)\) by taking a rational \(\alpha_{n+1}<\alpha_n\) sufficiently close to \(\alpha_n\).

In the translated coordinates of (2) start at angle zero and actions \(av\). The velocity of the old phase is
\(2(p-q\alpha_{n+1})>0\).
At the positive finite time
\[
 t_n=\frac{\pi}{4(p-q\alpha_{n+1})}
\]
the old phase equals \(\pi/2\). By (2) and (4) the trajectory pulled back by \(G_{n+1}^{-1}\) starts with norm less than \(2^{-n-2}\) and reaches norm greater than \(1\). It stays in the interior of \(D\) throughout since the translated trajectory is on an interior action torus. Denote the starting point in Cartesian coordinates by \(z_n\).

We specify convergence and preservation of all these finite pieces of orbit. Use the maximum of the component norms in fixed real coordinates, taking the order-zero norm of a real two-form on the real slice to dominate its Euclidean operator norm. After \(U_{n+1}\) is chosen, fix \(\rho_n>0\) so that within \(C^2(K)\) distance \(\rho_n\) the trajectory of the restricted pair from the **same point** \(z_n\) exists to time \(t_n\) and has final norm greater than \(1/2\). Here we consider smooth triples with real restrictions of the form and function. Such a radius exists because \(\Omega_{n+1}\) is nondegenerate on the compact real set \(D\), so the restricted vector field depends continuously in \(C^1\) on the pair in \(C^2\). The trajectory has positive distance from the boundary of \(D\). On a smaller tube inside \(D\), a vector field error at most \(\epsilon\) and a Lipschitz bound \(A\) give trajectory error at most \(\epsilon t_n e^{A t_n}\) up to first exit, by the integral equation and Gronwall's inequality. For small enough \(\epsilon\) this excludes exit from the tube and gives the desired margin.

At each step impose
\[
 \|U_{n+1}-U_n\|_{C^{n+2}(K)}
     <2^{-n-4}\min\bigl(\{1\}\cup\{\rho_j:0\le j<n\}\bigr).
                                                               \tag{8}
\]
All radii on the right were fixed at earlier steps. The tail after \(U_{j+1}\) is smaller than \(\rho_j\) in \(C^2\). Simultaneously ensure an irrational limit by enumerating the rationals \(r_0,r_1,\ldots\) and starting with a closed interval \(B_0'\subset(1/4,1/2)\) containing \(\alpha_0\) in its interior. Choose each new rational just below its predecessor in the interior of \(B_n'\), distinct from \(r_n\). Choose a closed interval \(B_{n+1}'\) around that rational in the interior of \(B_n'\), of length less than \(2^{-n-1}\), excluding \(r_n\). These conditions allow arbitrarily small frequency differences in (7). The limit \(\alpha\) is in all the intervals and is irrational. We can and do require \(B_{n+1}'\subset(\alpha_n-e^{-q^2},\alpha_n)\) with \(q\) the reduced denominator of \(\alpha_n\), by making the rational step and the interval sufficiently small. This makes explicit that we impose no Diophantine lower bound on the small divisors.

By (8) the triples converge smoothly on \(K\) to \((J,\Omega,H)\), smooth on the interior. The real restriction of \(\Omega\) is nondegenerate on \(D\) since it differs from \(\Omega_0\) by less than \(1/2\) in operator norm. It is closed as a limit of closed forms. The trajectories for this restricted pair from \(z_n\to0\) reach norm greater than \(1/2\) at their respective times \(t_n\). Moreover, in the original smooth Cartesian coordinates, the full Taylor series at zero satisfy
\[
 \widehat\Omega=\Omega_0,\qquad \widehat H=I_1-\alpha I_2,\qquad
 J(0)=J_0 .                                                    \tag{9}
\]
Indeed each finite stage equals the corresponding standard triple with coefficient \(\alpha_n\) on some neighborhood of zero, and every derivative at zero passes to the limit. The neighborhoods can shrink with \(n\).

## 4. Analytic realization and the formal canonical change

The structure \(J\) on the interior of \(K\) satisfies \(J^2=-1\). Its Nijenhuis tensor
\[
 [JU,JV]-J[JU,V]-J[U,JV]-[U,V]
\]
vanishes for all smooth vector fields \(U,V\), by \(C^1\) convergence from the integrable structures \(J_n\). We use the classical [Newlander–Nirenberg theorem](https://doi.org/10.2307/1970051) in the smooth case. A smooth almost complex structure on an open set of real dimension \(2m\) with vanishing Nijenhuis tensor admits smooth local coordinates to \(\mathbb C^m\) carrying it to the standard complex structure. Here \(m=4\).

In these coordinates \(H\) is holomorphic since \(dH\circ J=i\,dH\) passes to the limit. Also \(\Omega(JU,V)=i\Omega(U,V)\), so \(\Omega\) is of type \((2,0)\). As \(d\Omega=0\), the component of type \((2,1)\) gives the Cauchy–Riemann equations for all its coefficients. Conjugation \(\tau\) is antiholomorphic since \(D\tau\circ J=-J\circ D\tau\) with the target structure evaluated at \(\tau(z)\).

Take a local holomorphic coordinate map \(u\) centered at zero, normalized by a complex linear map so \(Du(0)=\mathrm{Id}\), possible by (9). On a conjugation-invariant neighborhood replace it by
\[
 \zeta(z)=\tfrac12\bigl(u(z)+\overline{u(\tau z)}\bigr).
\]
This is holomorphic with the same derivative at zero. It is locally invertible, intertwines conjugations and therefore identifies the real slice locally with \(\mathbb R^4\). In these real coordinates the restricted pair, denoted by \((\Omega',H')\), is real analytic and \(\Omega'(0)=\Omega_0\).

Set \(\Delta=\Omega'-\Omega_0\) and use the analytic one-form
\[
 \lambda_x(v)=\int_0^1 t\,\Delta_{tx}(x,v)\,dt .
\]
Then \(d\lambda=\Delta\), by differentiating under the integral and using \(d\Delta=0\) to obtain the integral of \(\partial_t(t^2\Delta_{tx})\) on constant arguments. Also \(\lambda=O(|x|^2)\). The forms \(\Omega_s'=\Omega_0+s\Delta\), \(0\le s\le1\), are nondegenerate on a common small ball. Solve
\(\iota_{Y_s}\Omega_s'=-\lambda\).
The field is analytic in space and \(O(|x|^2)\) uniformly in \(s\). Its flow \(\Psi_s\) from time zero exists to time one on a smaller ball, with derivative the identity at zero. It depends analytically on initial data, for example by complexifying on a common smaller ball and applying the uniformly convergent Picard iterations on successive short time intervals. The pullback has derivative
\[
 \frac{d}{ds}\Psi_s^*\Omega_s'
     =\Psi_s^*(\Delta+d\iota_{Y_s}\Omega_s')=0 .
\]
Thus \(H_{\rm an}=H'\circ\Psi_1\) is analytic in canonical coordinates.

Let \(F=\zeta^{-1}\circ\Psi_1\) on the real slice. This is a smooth local diffeomorphism tangent to the identity with
\[
 F^*\Omega=\Omega_0,\qquad H_{\rm an}=H\circ F.
\]
Taylor expansion commutes with differentiation, composition of maps fixing zero and pullback of forms. Thus
\(\widehat F^*\Omega_0=\widehat F^*\widehat\Omega=\Omega_0\)
by (9). The smooth inverse gives a formal inverse by the same composition rule. In particular \(\widehat F\) is a formal canonical transformation and
\[
 H_{\rm an}\circ\widehat F^{-1}=I_1-\alpha I_2
 \quad\text{as formal series}.                               \tag{10}
\]
The map \(F\) also transfers instability. For any sufficiently small fixed ball about zero in the original real slice, of radius less than \(1/2\) and with closure in the image of \(F\), take the first exits of the limit trajectories from that ball. Transporting these segments by \(F^{-1}\) gives trajectories from points tending to zero which reach the boundary of one fixed neighborhood in canonical coordinates. Shrinking this neighborhood gives strict escape.

## 5. Additional degrees of freedom and the normal form

Choose \(\omega_3,\ldots,\omega_d\) successively outside the rational span of the preceding frequencies beginning with \(1,-\alpha\). Each excluded set is countable. In canonical coordinates take
\[
 \mathcal H=H_{\rm an}+\sum_{j=3}^d\omega_j I_j .
\]
The extra oscillators can be kept at zero, so the escape persists. The quadratic part is elliptic, mixed in sign and has no nonzero integer resonance. The extension of (10) by the identity on the extra coordinates puts \(\mathcal H\) formally into the action polynomial \(Q=\sum_j\omega_j I_j\).

To see directly that there are no hidden higher action coefficients, consider any formal symplectic transformation tangent to the identity taking \(Q\) to an action series. If its first nonlinear homogeneous displacement is \(V\) of degree \(k\ge 2\), then \(d\iota_V\Omega_0=0\) by the lowest-degree symplectic equation, now using the standard form in \(d\) degrees of freedom. Thus \(V\) is Hamiltonian with homogeneous polynomial generator of degree \(k+1\), obtained by evaluating the closed one-form \(\iota_V\Omega_0\) on the radial vector field and dividing by \(k+1\). The degree \(k+1\) displacement of \(Q\) is \(dQ(V)\). It has zero average under independent rotations of all oscillator planes, since it is the derivative of the generator along the linear rotations up to sign. As an action polynomial it equals its average, hence vanishes. The formal flow of \(V\) then preserves \(Q\) exactly. Composing on the left with its time minus one map removes this displacement of the transformation without changing the transformed Hamiltonian. Iterating to arbitrary finite degree proves equality to \(Q\). The linear part of any canonical change preserving \(Q\) can first be removed by the same left composition with its inverse.

Consequently the Birkhoff series is linear in the actions and converges everywhere. The normalizing change was used only formally. This proves the theorem.
