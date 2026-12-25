# 第三十七章　只给代数运算和范数，怎样重新得到算子

给一个具体算子 $T$，$\langle v,T^*Tv\rangle=\|Tv\|^2$ 让每个向量都读出非负数。如果只给一个代数、一个星运算和一个范数，式中的向量还不存在。怎样先判定 $a^*a$ 的正性，再从代数自身造出足够多的向量读数？本章沿着谱、态和循环表示回答这个问题，补齐[第七章](07_state_extensions_and_universal_gns_representation.md)从具体代数出发时用到的先修。

## 37.1　自伴元的谱为什么在实轴上

**定义 37.1（抽象含幺 $C^*$ 代数）。** 设 $\mathcal A$ 是非零复含幺 Banach 代数，乘法满足 $\|ab\|\le\|a\|\|b\|$，单位为 $1$。其共轭线性对合 $a\mapsto a^*$ 满足 $1^*=1$、$(ab)^*=b^*a^*$ 与 $(a^*)^*=a$。若对所有 $a\in\mathcal A$ 都有 $\|a^*a\|=\|a\|^2$，就称 $\mathcal A$ 为抽象含幺 $C^*$ 代数。满足 $h^*=h$ 的元称为自伴元，满足 $a^*a=aa^*$ 的元称为正规元。

由单位的恒等式有 $\|1\|=\|1\|^2$，所以 $\|1\|=1$。若 $a\ne0$，则 $\|a\|^2=\|a^*a\|\le\|a^*\|\|a\|$，对 $a^*$ 再做一次同样估计，得 $\|a^*\|=\|a\|$。因此星运算和乘法都可移过范数极限。

记 $\sigma_{\mathcal A}(a)=\{\lambda\in\mathbb C:a-\lambda1\text{ 在 }\mathcal A\text{ 中不可逆}\}$。把 $\mathcal A$ 看成复 Banach 空间，左乘 $L_a:\mathcal A\to\mathcal A$ 满足 $\|L_a\|=\|a\|$，上界由次乘性给出，下界用 $L_a1=a$。若 $L_a$ 可逆，取 $b=L_a^{-1}1$，有 $ab=1$。又 $L_a(ba-1)=0$，单射性给 $ba=1$。反过来，若 $a$ 可逆，左乘 $a^{-1}$ 就是 $L_a$ 的逆。因此 $a$ 和 $L_a$ 的谱相同。由《泛函分析》[第十五章的谱紧性与谱半径公式](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/15_resolvent_and_spectral_radius.md)，$\sigma_{\mathcal A}(a)$ 是非空紧集，且
$$
r_{\mathcal A}(a)=\max_{\lambda\in\sigma_{\mathcal A}(a)}|\lambda|
                 =\lim_{n\to\infty}\|a^n\|^{1/n}.
\tag{37.1}
$$

**引理 37.2（实谱和正规元的范数）。** 自伴元的谱包含在 $\mathbb R$ 中。对每个正规元 $a$，有 $r_{\mathcal A}(a)=\|a\|$。

**证明。** 若 $h=h^*$ 且 $t\in\mathbb R$，范数收敛的指数幂级数给 $U_t=e^{ith}$。因为 $(U_t)^*=e^{-ith}$ 且两个指数互逆，所以 $\|U_t\|^2=\|(U_t)^*U_t\|=1$。若 $\lambda\in\sigma_{\mathcal A}(h)$，逐项用幂之差分解可将 $U_t-e^{it\lambda}1$ 写成 $(h-\lambda1)b$，其中 $b$ 是与 $h$ 交换的范数收敛级数。具体来说，第 $n$ 项的差 $h^n-\lambda^n1$ 取出 $h-\lambda1$ 后，余项的范数至多为 $n\max(1,\|h\|,|\lambda|)^{n-1}$，足以保证收敛。在含幺代数中，两个交换因子的积若可逆，各因子也可逆，因为因子和乘积的逆交换。因此 $e^{it\lambda}$ 在 $U_t$ 的谱中。由 $\|U_t\|=1$，正负 $t$ 都给 $e^{-t\operatorname{Im}\lambda}\le1$，故 $\operatorname{Im}\lambda=0$。

若 $a$ 正规，则 $a^2$ 正规，且
$$
\|a^2\|^2=\|(a^*)^2a^2\|=\|(a^*a)^2\|=\|a^*a\|^2=\|a\|^4.
$$
第三步对自伴元 $a^*a$ 使用 $C^*$ 恒等式。迭代得到 $\|a^{2^j}\|^{1/2^j}=\|a\|$，再用 (37.1) 即得结论。

## 37.2　用自伴元的谱定义函数

**命题 37.3（自伴元的连续函数演算）。** 设 $h=h^*$，$K=\sigma_{\mathcal A}(h)$。多项式代入 $p\mapsto p(h)$ 唯一延拓为含幺等距星同构
$$
C(K)\longrightarrow C^*(1,h)\subseteq\mathcal A,\qquad f\longmapsto f(h),
\tag{37.2}
$$
其中 $C(K)$ 是取上确界范数和点态共轭的复连续函数代数，$C^*(1,h)$ 是含 $1,h$ 的最小闭星子代数。并且在整个 $\mathcal A$ 中有 $\sigma_{\mathcal A}(f(h))=f(K)$。

**证明。** 对给定复数 $z$，把非恒定的 $p(t)-z$ 在 $\mathbb C$ 上分解为一次因子。代入 $h$ 后各因子交换，乘积可逆等价于每个因子可逆。因此 $\sigma_{\mathcal A}(p(h))=p(K)$，常数多项式时也直接成立。$p(h)$ 与其伴随都是 $h$ 的多项式，所以 $p(h)$ 正规。引理 37.2 给 $\|p(h)\|=\max_{t\in K}|p(t)|$。

复多项式在 $C(K)$ 中一致稠密。这里用《点集拓扑》[第二百三十章的 Stone–Weierstrass 定理](https://github.com/glenzli/math-library/blob/main/books/point-set-topology/230_stone_weierstrass_and_lattice_approximation.md)，因为 $K\subset\mathbb R$ 上的实多项式含常数且分离点，再分别逼近实部与虚部。等距与完备性给出延拓，乘法和伴随由连续性保留，值域就是多项式的范数闭包 $C^*(1,h)$。

若 $z\notin f(K)$，则 $(f-z)^{-1}$ 是 $K$ 上的连续函数，代入 (37.2) 给 $f(h)-z1$ 的逆。若 $z\in f(K)$，取 $u_n(t)=\max\{0,1-n|f(t)-z|\}$。由等距性，$\|u_n(h)\|=1$，而 $\|(f(h)-z1)u_n(h)\|\le1/n$。若 $f(h)-z1$ 在 $\mathcal A$ 内有逆，用这一个逆乘回去就与 $\|u_n(h)\|=1$ 矛盾。因此 $z$ 仍在整个 $\mathcal A$ 的谱中。

## 37.3　平方的范数条件怎样推出正性

暂称 $h$ 为谱正元，若 $h=h^*$ 且 $\sigma_{\mathcal A}(h)\subseteq[0,\infty)$。这可用范数检验。对 $t\ge\|h\|$，由引理 37.2，有 $\|t1-h\|\le t$ 当且仅当谱中每个 $s$ 都满足 $|t-s|\le t$，也就是 $s\ge0$。因此谱正元允许相加。若 $h,k$ 都谱正，分别用 $t=\|h\|$、$s=\|k\|$ 检验，再由三角不等式得 $\|(t+s)1-(h+k)\|\le t+s$，故 $h+k$ 谱正。一个元及其相反数都谱正时，其谱只能是 $\{0\}$，所以它的范数为零。

**定理 37.4（$a^*a$ 的正性）。** 谱正元恰是形如 $a^*a$ 的元。每个谱正元有谱正平方根。若 $h$ 谱正，则 $x^*hx$ 也谱正。

**证明。** 首先，对代数内的 $x,y$，若 $1-yx$ 可逆，则
$$
(1-xy)^{-1}=1+x(1-yx)^{-1}y .
\tag{37.3}
$$
左右乘回 $1-xy$ 可直接验证。交换 $x,y$ 得反向，缩放后得 $\sigma_{\mathcal A}(xy)\setminus\{0\}=\sigma_{\mathcal A}(yx)\setminus\{0\}$。

设 $h=a^*a$。若其谱有负点，令 $f(t)=\sqrt{\max\{-t,0\}}$，取 $b=a f(h)$。由连续函数演算，$b^*b=f(h)h f(h)$ 对应函数 $t\mapsto t f(t)^2$。它的谱非正，且在那个负点的取值严格为负，所以 $b^*b\ne0$。由 (37.3)，自伴元 $bb^*$ 的非零谱也都为负。因此 $-b^*b$、$-bb^*$ 都谱正。

另一方面，把 $b$ 写成 $u+iv$，其中 $u=(b+b^*)/2$、$v=(b-b^*)/(2i)$ 自伴，则
$$
b^*b+bb^*=2(u^2+v^2).
$$
由自伴元的多项式谱映射，$u^2,v^2$ 都谱正。谱正元的加法性质表明 $b^*b+bb^*$ 及其相反数都谱正，故和为零。于是 $b^*b=-bb^*$ 同时谱正和谱非正，必为零。这个矛盾排除了 $h$ 的负谱点。

反过来，若 $h$ 谱正，用 (37.2) 代入平方根函数，得谱正自伴元 $s=h^{1/2}$，满足 $s^*s=s^2=h$。于是 $x^*hx=(sx)^*(sx)$ 也是谱正元。此后将谱正元简称为正元，并以 $h\le k$ 表示 $k-h$ 为正元。

## 37.4　态的构造和忠实表示

**命题 37.5（单位上的范数检验和取到范数的态）。** 称有界复线性泛函 $\varphi:\mathcal A\to\mathbb C$ 为态，若它在正元上非负且 $\varphi(1)=1$。有界复线性泛函是态当且仅当 $\varphi(1)=\|\varphi\|=1$。对每个 $a\in\mathcal A$，有一个态使
$$
\varphi(a^*a)=\|a\|^2.
\tag{37.4}
$$

**证明。** 若 $\varphi$ 是态，则 $(x,y)\mapsto\varphi(x^*y)$ 是半正定型。其对角值是非负实数，极化给出共轭对称；对 $(x+\lambda y)^*(x+\lambda y)$ 的正性应用二次式判别，得 Cauchy–Schwarz 不等式。由定理 37.4 和自伴谱映射，有 $0\le a^*a\le\|a\|^2 1$，所以
$$
|\varphi(a)|^2\le\varphi(1)\varphi(a^*a)\le\|a\|^2.
$$
结合 $\varphi(1)=1$ 得 $\|\varphi\|=1$。

反过来，设 $\varphi(1)=\|\varphi\|=1$。对自伴元 $h$ 与实数 $t$，有
$$
|1+it\varphi(h)|^2\le\|1+ith\|^2=\|1+t^2h^2\|\le1+t^2\|h\|^2.
$$
比较正负小 $t$ 的一次项，得 $\operatorname{Im}\varphi(h)=0$。若 $h$ 为非零正元，令 $b=h/\|h\|$。谱演算给 $\|1-b\|\le1$，故 $\varphi(b)=1-\varphi(1-b)\ge0$。零元的读数也非负。

取 $h=a^*a$。由引理 37.2 和定理 37.4，$\lambda=\|h\|=\|a\|^2$ 是 $h$ 的谱点。在 $\lambda$ 对 (37.2) 的函数取值，得到 $C^*(1,h)$ 上范数为一、在单位处取一的复线性泛函。将它的实部按《泛函分析》[第四章的 Hahn–Banach 定理](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/04_hahn_banach_real_extension.md)等范延拓成 $\mathcal A$ 上的实线性泛函 $u$，令 $\varphi(x)=u(x)-iu(ix)$。它复线性且延拓原取值。由 $\operatorname{Re}\varphi=u$ 和 $\|u\|\le1$，对 $x$ 旋转相位即得 $|\varphi(x)|\le\|x\|$。又 $\varphi(1)=1$，故 $\|\varphi\|=1$。用已证的判据得 $\varphi$ 是态，且它在 $h$ 处的值正是 $\lambda$。

**定理 37.6（含幺 Gelfand–Naimark 表示）。** 每个非零抽象含幺 $C^*$ 代数 $\mathcal A$ 都有一个含幺等距星同态 $\pi:\mathcal A\to\mathcal B(H)$，其中 $H$ 为复 Hilbert 空间。其像是范数闭的星子代数，因而 $\mathcal A$ 与一个具体含幺 $C^*$ 代数等距星同构。

**证明。** 对每个态 $\varphi$，用 $\langle x,y\rangle_\varphi=\varphi(x^*y)$ 构造商空间。其零向量集 $N_\varphi=\{x:\varphi(x^*x)=0\}$ 是线性子空间，因为内积不等式给 $\langle x,y\rangle_\varphi=0$ 对 $x\in N_\varphi$、任意 $y$ 成立。它还是左理想。事实上，定理 37.4 对正元 $\|a\|^2 1-a^*a$ 的夹乘给
$$
\varphi(x^*a^*ax)\le \|a\|^2\varphi(x^*x).
$$
在商 $\mathcal A/N_\varphi$ 完备化所得的 Hilbert 空间 $H_\varphi$ 上，左乘 $a$ 因此下降为有界算子 $\pi_\varphi(a)$，且 $\|\pi_\varphi(a)\|\le\|a\|$。在稠密的商空间中，左乘直接保持单位和乘法，且 $\langle [x],\pi_\varphi(a)[y]\rangle_\varphi=\langle\pi_\varphi(a^*)[x],[y]\rangle_\varphi$，所以也保持伴随。单位向量 $\xi_\varphi=[1]$ 满足 $\|\pi_\varphi(a)\xi_\varphi\|^2=\varphi(a^*a)$。

取所有 $H_\varphi$ 的 Hilbert 直和，在每个坐标上按 $\pi_\varphi(a)$ 作用。坐标算子的一致范数界保证直和上的 $\pi(a)$ 有界且 $\|\pi(a)\|\le\|a\|$，也使星同态等式在整个直和上成立。由命题 37.5，对每个 $a$，某个坐标的单位向量 $\xi_\varphi$ 使 $\|\pi_\varphi(a)\xi_\varphi\|=\|a\|$，所以 $\|\pi(a)\|=\|a\|$。等距性给单射，完备性给闭像，结论成立。

第七章已经在一个具体代数上验证了读数如何保留全部范数。这里先从抽象公理证明平方为正，再构造这些读数。若进一步假设代数交换，可接读《泛函分析》[第六十一章的交换具体 $C^*$ 代数表示](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/61_normal_operators_commutative_cstar_and_continuous_calculus.md)，把所得代数识别为紧空间上的连续函数。

## 37.5　没有单位时，怎样添一个单位

[第十九章](19_toeplitz_extension_and_hardy_compression.md)的紧算子正好说明，有用的代数可以作为更大代数中的无单位理想出现。给抽象代数添入一个单位时，必须同时确定新旧元素之间的范数。左乘提供了一个可以直接计算的范数。

**推论 37.7（单位化与一般表示）。** 设 $\mathcal A$ 是非零无单位复 Banach 星代数，仍满足 $C^*$ 恒等式。在 $\mathcal A$ 作为 Banach 空间时的有界算子代数中，令
$$
\widetilde{\mathcal A}=\{T_{a,\lambda}=L_a+\lambda I_{\mathcal A}:a\in\mathcal A,\ \lambda\in\mathbb C\},
\qquad T_{a,\lambda}^{\sharp}=T_{a^*,\overline{\lambda}} .
$$
这里 $I_{\mathcal A}$ 是 Banach 空间上的恒等算子，星运算 $\sharp$ 由所列公式定义。用算子范数，$\widetilde{\mathcal A}$ 是含幺 $C^*$ 代数，$a\mapsto L_a$ 将 $\mathcal A$ 等距嵌为其中的闭星理想。因此 $\mathcal A$ 也有等距的 Hilbert 空间星表示。

**证明。** 星运算仍等距，因第一节相应证明只用乘法和 $C^*$ 恒等式。对 $a\ne0$，取 $x=a^*/\|a\|$，则 $\|x\|=1$ 且 $\|ax\|=\|aa^*\|/\|a\|=\|a\|$。所以 $\|L_a\|=\|a\|$，这也包含 $a=0$。若 $I_{\mathcal A}=L_e$，则 $e$ 是左单位。取星运算得 $e^*$ 是右单位，而 $ee^*$ 同时等于 $e$ 和 $e^*$，所以 $e$ 就是原代数的单位，与假设矛盾。这说明 $T_{a,\lambda}$ 的两个分量唯一确定。计算
$$
T_{a,\lambda}T_{b,\mu}=T_{ab+\mu a+\lambda b,\lambda\mu}
$$
可见乘法、理想性质和 $\sharp$ 的对合规则都成立。$L(\mathcal A)$ 等距且完备，在 $\mathcal B(\mathcal A)$ 中闭，因此 $d=\operatorname{dist}(I_{\mathcal A},L(\mathcal A))>0$。由 $\|T_{a,\lambda}\|\ge d|\lambda|$，任一 Cauchy 列的标量部分收敛，减去这个部分后左乘部分也收敛到 $L(\mathcal A)$ 中，故 $\widetilde{\mathcal A}$ 完备。

对 $\mathcal A$ 中任意 $x,y$，右边的乘法在原代数内进行，并满足 $(Tx)^*y=x^*(T^\sharp y)$。令 $y=Tx$，由 $C^*$ 恒等式及次乘性得
$$
\|Tx\|^2=\|x^*(T^\sharp T)x\|\le\|x\|^2\|T^\sharp T\|.
$$
所以 $\|T\|^2\le\|T^\sharp T\|\le\|T^\sharp\|\|T\|$。对 $T$ 和 $T^\sharp$ 分别用此估计，得到 $\|T\|=\|T^\sharp\|$，零算子时也成立。因此 $\|T^\sharp T\|=\|T\|^2$。将定理 37.6 应用于单位化，再把表示限制到 $L(\mathcal A)$，就得到原代数所需的等距星表示。

## 习题

[查看本章题解](SOLUTIONS.md#第三十七章)

<div data-mb-exercise="ch37-ex01">

**练习 37.1（用范数识别正元）。** 在 $M_3(\mathbb C)$ 的算子范数下取 $h=\operatorname{diag}(-2,0,3)$。求谱和范数，验证 $\|3I-h\|>3$，并分别计算 $h$ 的正部、负部及两者的谱正平方根。说明两个部为何相乘为零。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2（非零谱一致，零点怎样留下）。** 在 $\ell^2(\mathbb N_0)$ 上取单边右移 $Se_j=e_{j+1}$。计算 $S^*S$ 与 $SS^*$ 的谱，给出 $SS^*-\lambda I$ 在 $\lambda\notin\{0,1\}$ 时的逆，并说明 (37.3) 为什么没有要求两边在零点也一致。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3（只核对单位值够不够）。** 在 $M_2(\mathbb C)$ 上取 $\lambda(a)=2a_{11}-a_{22}$。求 $\lambda(I)$ 和 $\|\lambda\|$，给一个它读成负数的正元，并解释命题 37.5 中哪一项检验失败。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4（不先假定表示连续）。** 设 $\mathcal A,\mathcal B$ 为两个非零含幺 $C^*$ 代数，$T:\mathcal A\to\mathcal B$ 是含幺复线性星同态。先证明 $\sigma_{\mathcal B}(T(a))\subseteq\sigma_{\mathcal A}(a)$，再用它和 $C^*$ 恒等式证明 $\|T(a)\|\le\|a\|$。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5（用序列商上的两个读数区分谱点）。** 在逐点运算的复有界序列空间中，令 $\mathcal A=\ell^\infty/c_0$，其中 $c_0$ 是趋于零的序列组成的闭理想。证明商范数是 $\|[x]\|=\limsup_n|x_n|$，核对星运算与 $C^*$ 恒等式。令 $a=[((-1)^n)_{n\ge1}]$，计算它的谱，并构造在 $a$ 处分别取 $1$、$-1$ 的两个态。

</div>

<div data-mb-exercise="ch37-ex06">

**练习 37.6（给趋零序列添一个常数尾部）。** 设 $\mathcal A=c_0$，使用逐点运算、点态共轭和上确界范数。证明它没有单位。对 $a\in c_0$ 及 $\lambda\in\mathbb C$，计算 $\|L_a+\lambda I_{\mathcal A}\|$，由此把推论 37.7 的单位化与全体收敛序列明确对应起来。

</div>
