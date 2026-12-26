# 第二章　群概形的核与非约化纤维

在整数系数上，取平方把乘法群送到自身，核的坐标环是 $\mathbb Z[t]/(t^2-1)$。换到底环 $\mathbb Q$，方程给出两个不同的根。换成特征二，$t^2-1=(t-1)^2$，两个根在域值点上合成一个。环中还留着平方为零的元素 $t-1$。要在换底环以后保留这一差别，核的定义就必须保存等式的整个商环。

## 2.1　沿目标群的单位取纤维

沿用[第一章](01_points_functors_and_hopf_algebras.md)的交换基环 $k$，令 $G=\operatorname{Spec}A$、$H=\operatorname{Spec}B$ 是仿射群概形。设 $\varphi:G\to H$ 为群概形态射，对应的 Hopf 代数同态记作 $f:B\to A$。$H$ 的单位态射 $\operatorname{Spec}k\to H$ 由余单位 $\varepsilon_B:B\to k$ 给出。给定一个测试代数 $R$ 和 $\alpha:A\to R$，它在 $H(R)$ 上的像是 $\alpha f$，而 $H(R)$ 的单位是 $\iota_R\varepsilon_B$。于是核的所有方程都可以从要求这两个同态相等而得到。

**定理 2.1（仿射群概形的核）。** 令 $J=\ker\varepsilon_B$，记 $I=A f(J)$ 为 $A$ 中由 $f(J)$ 生成的理想。群概形态射 $\varphi$ 的核由闭子概形 $K=\operatorname{Spec}(A/I)\subseteq G$ 表示。对于每个交换 $k$-代数 $R$，该闭浸入把 $K(R)$ 识别为 $\ker(G(R)\to H(R))$。商映射 $A\to A/I$ 与群结构对应的坐标同态相容。

**证明。** 对任意 $b\in B$，记 $u_B:k\to B$ 为结构同态，有 $b-u_B(\varepsilon_B(b))\in J$。如果 $\alpha:A\to R$ 满足 $\alpha f=\iota_R\varepsilon_B$，则 $\alpha$ 在 $f(J)$ 上为零，因而在 $I$ 上为零。反过来，$\alpha(I)=0$ 时，由上述分解有

$$
\alpha f(b)=\alpha f\bigl(u_B(\varepsilon_B(b))\bigr)
=\iota_R\varepsilon_B(b).
$$

故核条件等价于 $\alpha$ 通过 $A/I$ 唯一分解。这个对应自然于 $R$，也表明 $K$ 是纤维积 $G\times_H\operatorname{Spec}k$，其中右箭头是单位。商映射是满射，因而给出闭浸入。

还可直接检查群运算怎样下降到商。由于 $\varepsilon_Bu_B=\mathrm{id}_k$，作为 $k$-模有 $B=u_B(k)\oplus J$。因此 $\ker(\varepsilon_B\otimes\varepsilon_B)$ 在 $B\otimes B$ 中是来自 $J\otimes B$ 与 $B\otimes J$ 的像之和。由余单位恒等式，$(\varepsilon_B\otimes\varepsilon_B)\Delta_B(b)=\varepsilon_B(b)$。所以 $\Delta_B(J)$ 落在这两个像之和中。应用 $f\otimes f$ 并记 $q:A\to A/I$ 为商映射，可知 $(q\otimes q)\Delta_A$ 杀掉 $f(J)$，进而杀掉其生成的理想 $I$。同样，$\varepsilon_A f=\varepsilon_B$ 给出 $\varepsilon_A(I)=0$。由于取逆保持单位，$\varepsilon_B S_B=\varepsilon_B$，故 $S_B(J)\subseteq J$。反极相容式 $S_A f=fS_B$ 随即给出 $S_A(I)\subseteq I$。于是余乘、余单位和反极都能通过商映射下降。它们在点上正是原来群运算的限制，而每个 $\ker(G(R)\to H(R))$ 是子群，故由第一章定理 1.2 知这些商上的运算满足全部 Hopf 恒等式。$\square$

这个构造即使在 $G(k)\to H(k)$ 的核只有单位时仍保留理想 $I$ 的全部信息。例如第一章的行列式态射对应 $k[t,t^{-1}]\to A_n$，送 $t$ 到 $D$。目标的单位由 $t-1$ 给出，于是核的方程是 $D-1=0$。对任意测试代数 $R$，这正是 $\mathrm{SL}_n(R)$ 的定义。

## 2.2　换底环时，核的方程怎样变

设 $k\to k'$ 为任意交换含幺环同态。仿射概形 $\operatorname{Spec}A$ 的**基变换**是 $\operatorname{Spec}(A\otimes_k k')$，它是沿 $\operatorname{Spec}k'\to\operatorname{Spec}k$ 的纤维积。若 $R$ 是交换 $k'$-代数，也把它视为交换 $k$-代数。两个点集

$$
\operatorname{Hom}_{k'\text{-alg}}(A\otimes_k k',R)
\quad\text{和}\quad
\operatorname{Hom}_{k\text{-alg}}(A,R)
$$

自然对应。一个方向沿 $a\mapsto a\otimes 1$ 限制，反方向送 $\alpha$ 到 $a\otimes\lambda\mapsto\alpha(a)\iota_R'(\lambda)$，这里 $\iota_R':k'\to R$ 是新的结构同态。两者互逆，因为 $a\otimes\lambda=(a\otimes 1)(1\otimes\lambda)$。乘法、单位及逆在新的点集上由同样的运算给出。

**命题 2.2（核与任意基变换相容）。** 对定理 2.1 中的 $\varphi:G\to H$ 和任意 $k\to k'$，有典范群概形同构 $(\ker\varphi)_{k'}\cong\ker(\varphi_{k'})$。令 $A'=A\otimes_k k'$，以 $IA'$ 记 $I$ 的像在 $A'$ 中生成的理想，这个同构在坐标环上由

$$
(A/I)\otimes_k k'\ \cong\ A'/IA'
$$

给出。

**证明。** 写 $B'=B\otimes_k k'$。原来的直和 $B=u_B(k)\oplus J$ 张量后仍是直和，因此新余单位的核就是 $J\otimes_k k'$ 的像。将其沿 $f\otimes \mathrm{id}_{k'}$ 送到 $A'$，生成的理想恰为 $IA'$。一方面，$f(j)\otimes\lambda=(f(j)\otimes 1)(1\otimes\lambda)$ 属于 $IA'$。另一方面，原来的生成元 $f(j)\otimes 1$ 都来自这些像。因此由定理 2.1，新核的环为 $A'/IA'$。

同构可直接写在生成元上，$[a]\otimes\lambda$ 对应 $[a\otimes\lambda]$。这条映射良定义，因为换代表元素的差落在 $IA'$ 中。反向将 $a\otimes\lambda\mapsto [a]\otimes\lambda$ 通过 $A'/IA'$ 分解，因为 $I$ 的像在右侧被杀掉。两条式子在所有纯张量的类上互逆。再用上面的点集对应，任一点属于两个核的条件同是 $\alpha f=\iota_R\varepsilon_B$，同构在每个测试代数上就是这份群的同一识别，故保持群律。$\square$

例如 $\mathbb Z\to\mathbb F_2$ 不平坦，因为乘以 $2$ 在 $\mathbb Z$ 上单射，张量到 $\mathbb F_2$ 后却成了零映射。命题仍适用，因为增广理想处用的是直和分裂，商环处直接构造了互逆映射。因此换成特征二以后，核的公式会保留重根的整个商环。

## 2.3　单位根群的幂零点

给定整数 $m\geq 1$，**单位根群** $\mu_m$ 是幂映射 $t\mapsto t^m$ 在 $\mathbb G_{\mathrm m}$ 上的核。交换性使该幂映射在每个测试代数上为群同态，且幂和换系数相容。其坐标同态送 $t$ 到 $t^m$。因此定理 2.1 给出

$$
\mathcal O(\mu_m)=k[t,t^{-1}]/(t^m-1)\ \cong\ k[t]/(t^m-1),
$$

因为商环中 $t$ 的逆为 $t^{m-1}$。余乘法仍有 $\Delta(t)=t\otimes t$，点函子给出 $\mu_m(R)=\{z\in R^\times\mid z^m=1\}$。若 $k$ 非零，由首一多项式 $t^m-1$ 的带余除法，坐标环在 $k$ 上以 $1,t,\ldots,t^{m-1}$ 为基。零基环给出零坐标环。

**命题 2.3（何时出现非约化）。** 设 $k$ 是域，$m\geq 1$。若 $\operatorname{char}k=0$，或 $\operatorname{char}k=p>0$ 且 $p\nmid m$，则 $\mathcal O(\mu_m)$ 为约化环，即没有非零幂零元素。若 $\operatorname{char}k=p>0$ 且 $m=p^e n$，其中 $e\geq1$、$p\nmid n$，则 $t^n-1$ 在 $\mathcal O(\mu_m)$ 中的类非零，且其 $p^e$ 次幂为零。

**证明。** 在第一种情形，$m$ 是 $k$ 中的非零元，所以 $t^m-1$ 与导数 $mt^{m-1}$ 互素。若某个不可约因子在 $t^m-1$ 中重现，则它也整除导数，矛盾。于是 $t^m-1$ 是互异不可约多项式的积，商环由中国剩余定理成为相应域的直积，因此约化。

在第二种情形，特征 $p$ 下 $(u-v)^p=u^p-v^p$，因为中间的二项式系数能被 $p$ 整除。反复使用这一等式得 $t^m-1=(t^n-1)^{p^e}$，所以所述次幂为零。原多项式 $t^n-1$ 的次数 $n$ 小于 $m$，不能被 $t^m-1$ 整除，故它的类非零。$\square$

当 $m=p$ 时，置 $s=t-1$ 给出 $k[t]/(t^p-1)\cong k[s]/(s^p)$。在任意扩域 $K/k$ 中，$s^p=0$ 只允许 $s=0$，故 $\mu_p(K)=\{1\}$。在 $R=k[\eta]/(\eta^2)$ 中，每个元素写作 $a+b\eta$，且 $(a+b\eta)^p=a^p$。要求这个值为 $1$ 等价于 $a=1$，因此

$$
\mu_p(R)=\{1+b\eta\mid b\in k\},\qquad
(1+b\eta)(1+c\eta)=1+(b+c)\eta .
$$

这组额外的点被投影 $R\to k,\ \eta\mapsto 0$ 全部送到单位。即便检验了所有扩域上的点，还可以用有幂零元的测试代数区分 $\mu_p$ 与平凡群概形 $\operatorname{Spec}k$。

## 2.4　常值有限群如何取点

对有限抽象群 $\Gamma$，其**常值群概形**用函数环 $k^\Gamma=\prod_{g\in\Gamma}k$ 表示，记作 $\underline\Gamma$。令 $e_g\in k^\Gamma$ 为在 $g$ 处取 $1$、在其他元素处取 $0$ 的函数。环 $k^\Gamma\otimes_k k^\Gamma$ 与 $k^{\Gamma\times\Gamma}$ 自然同构，因为 $e_g\otimes e_h$ 映到点 $(g,h)$ 的示性函数，给出两侧的 $k$-基，并保持乘法。群乘法、单位和取逆对应的坐标同态对 $a\in k^\Gamma$ 给出

$$
\Delta(a)(g,h)=a(gh),\qquad
\varepsilon(a)=a(1_\Gamma),\qquad
S(a)(g)=a(g^{-1}).
$$

例如余结合律要求三元组 $(g,h,j)$ 上的两个取值 $a((gh)j)$ 与 $a(g(hj))$ 相等。单位和反极恒等式分别在 $\Gamma$ 的单位和 $g^{-1}g,gg^{-1}$ 上化为对应的群公理，所以这些同态定义了 Hopf 结构。

任一 $k^\Gamma\to R$ 将 $e_g$ 送到满足 $E_g^2=E_g$、$E_gE_h=0$（$g\ne h$）、$\sum_gE_g=1$ 的一组幂等元。反过来，这些关系保证 $\sum_g a_ge_g\mapsto\sum_g\iota_R(a_g)E_g$ 是代数同态。因此在一个域上，每个点恰好选出一个 $g$，两点相乘后选出相应的乘积。具有多个正交幂等元的测试代数可以在不同分量上选不同的群元素。

特别地，在特征 $p$ 的域 $k$ 上，常值群 $\underline{\mathbb Z/p\mathbb Z}$ 的坐标环 $k^p$ 是约化的，而 $\mu_p$ 的坐标环含有非零幂零元。前者有 $p$ 个 $k$-点，后者只有一个。在 $k[\eta]/(\eta^2)$ 上，常值群仍只有这 $p$ 个点，因为幂等元 $a+b\eta$ 必满足 $a^2=a$ 与 $(2a-1)b=0$，从而 $a\in\{0,1\}$ 且 $b=0$。此时核中的 $1+b\eta$ 显示，$\mu_p$ 中改变一点可以发生在保持约化值的方向上。

## 2.5　习题

<div data-mb-exercise="ags-determinant-kernel">

**习题 2.1。** 从定理 2.1 出发计算 $\det:\mathrm{GL}_n\to\mathbb G_{\mathrm m}$ 的核的坐标环，消去表示 $\det(X)^{-1}$ 的生成元 $w$。再写出换到任意 $k'$ 后的坐标环，说明哪条方程与基变换相容。

</div>

<div data-mb-exercise="ags-additive-frobenius">

**习题 2.2。** 设 $k$ 是特征 $p>0$ 的域。由 $\mathbb G_{\mathrm a}$ 的点映射 $z\mapsto z^p$ 得到一个群概形态射，求它的核 $\alpha_p$ 及其余乘法。比较 $\alpha_p$ 与 $\mu_p$ 的底层概形。再证明每个群概形态射 $\alpha_p\to\mu_p$ 都经 $\mu_p$ 的单位态射分解。可考察 $k[s]/(s^p)$ 中满足 $\Delta(a)=a\otimes a$、$\varepsilon(a)=1$ 的元素 $a$ 的最高次项。

</div>

<div data-mb-exercise="ags-square-kernel-specialization">

**习题 2.3。** 在 $k=\mathbb Z$ 上给出 $\mu_2$ 坐标环的一组 $\mathbb Z$-基，并比较它在 $\mathbb Q$ 和 $\mathbb F_2$ 上的两个基变换。分别确定坐标环、在对应底域上的点群，以及哪一个纤维约化。

</div>

<div data-mb-exercise="ags-dual-number-roots">

**习题 2.4。** 设 $k$ 为任意域，$R=k[\eta]/(\eta^2)$，$m\geq1$。用 $(u,v)\in k^\times\times k$ 将 $R^\times$ 的元素写成 $u(1+v\eta)$。确定 $\mu_m(R)$ 和其群律，区分整数 $m$ 在 $k$ 中为零和非零两种情形。

</div>

<div data-mb-exercise="ags-constant-cube-roots">

**习题 2.5。** 在 $\mathbb R$ 上比较 $\mu_3$ 和常值群概形 $\underline{\mathbb Z/3\mathbb Z}$ 的实点，说明两者在实数底域上不同构。证明基变换到 $\mathbb C$ 后两者成为同构的群概形，再算出它们在测试代数 $\mathbb C\times\mathbb C$ 上各有多少个点。

</div>
