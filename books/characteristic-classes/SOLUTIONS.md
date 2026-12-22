# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 连续角 $\alpha(\theta)=-2\theta+3\sin\theta$ 的首尾值为 $0$ 和 $-4\pi$，所以由定义 1.4，$\deg g=-2$。目标模型的转移函数是 $g_{-2}(\gamma(\theta))=R_{-2\theta}$，故所需的北侧边界变换为
$$
(g_{-2}g^{-1})(\gamma(\theta))=R_{-3\sin\theta}.
$$
在整个北盘上取 $A_N(w)=R_{-3\operatorname{Im}w}$，它在 $w=e^{i\theta}$ 时恰好给出这个边界值。在北侧令 $u\mapsto A_N(w)u$，南侧不动。赤道上有 $A_N g=g_{-2}$，所以两条规则按定理 1.8 证明中的接缝检验相合。北侧用 $A_N^{-1}$、南侧仍不动给出连续逆。这就是所求同构。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 按命题 1.6 证明中的坐标公式，新的转移函数在 $\gamma(\theta)$ 处是
$$
R_\theta R_\theta R_{-\theta}=R_\theta.
$$
然而两个变换各自的绕数都是 $1$，由引理 1.5，哪一个都不能延拓到相应的闭半球。转移函数没变，只说明两边的绕数贡献相抵，不说明每边的贡献都是零。

作为可以延拓的例子，在两个半球各自的盘坐标中都用 $A(w)=R_{\operatorname{Im}w}$。它在每个盘上连续且不是常值；两个边界值都等于 $R_{\sin\theta}$。由于旋转彼此交换，把 $g_1$ 左乘这个旋转、右乘其逆，所得仍是 $g_1$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 设北半球单位截面的北坐标为 $b:H_N\to S^1$。由南到北的接缝规则，赤道上的南坐标为 $g^{-1}(b|_C)$，其中旋转仍认作单位复数。由引理 1.5，$\deg(b|_C)=0$，所以沿 $\theta$ 递增所读出的绕数是
$$
\deg(g^{-1})+\deg(b|_C)=-\deg g.
$$
南半球的正向边界与 $\theta$ 递增方向相反。若沿原方向的一条连续角是 $\alpha(\theta)$，沿反方向可用 $\alpha(2\pi-\theta)$，首尾差取负。所以沿南半球正向边界读出的绕数是 $\deg g$，由命题 1.10，这才是 $e(E_g)$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 在两边的纤维坐标中都用复共轭 $J(u)=\overline u$。它是反定向的实线性等距映射，且
$$
J(R_{m\theta}u)=e^{-im\theta}\overline u=R_{-m\theta}J(u).
$$
因此一对按 $E_m$ 接缝识别的向量，取共轭后按 $E_{-m}$ 的接缝识别。由商拓扑得到连续的丛映射，在两边再取一次共轭便给出连续逆。

若要求保定向，定理 1.8 要求 $m=-m$，即 $m=0$。此时积丛的恒等映射就给出保定向同构；不必使用共轭。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 在闭盘上，$|a^2\overline w^{\,2}|\le a^2<1$，故分母处处不为零。在 $|w|=1$ 时，
$$
w^2(1-a^2\overline w^{\,2})=w^2-a^2,
$$
于是 $s_N(w)=w^2$，正好是把南侧的 $1$ 按 $E_2$ 的接缝换到北坐标所得的值。两部分因此拼成连续截面。南侧无零点，北侧分子恰在 $w=a$ 和 $w=-a$ 为零。

取一个零点 $b\in\{a,-a\}$，再取 $0<\rho<\min\{1-a,2a\}$。小盘 $|w-b|\le\rho$ 在北盘内部，且不含另一个零点。写成
$$
s_N(w)=(w-b)Q(w),\qquad Q(w)=\frac{w+b}{1-a^2\overline w^{\,2}}.
$$
$Q$ 在整个小盘上非零。用 $w=b+\rho\zeta$ 把小盘化为单位盘，引理 1.5 表明 $Q/|Q|$ 在小圆上的绕数为零。沿逆时针小圆 $w=b+\rho e^{i\theta}$，另一个归一化因子 $(w-b)/|w-b|$ 等于 $e^{i\theta}$，绕数为 $1$。由引理 1.5 的乘积公式，截面的归一化方向在每个小圆上都转了正一圈。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 在剪开区间上取
$$
a(t)=
\begin{cases}
1-t/t_*,&0\le t\le t_*,\\
-(t-t_*)/(1-t_*),&t_*\le t\le1.
\end{cases}
$$
两段在 $t_*$ 处同为零，所以 $a$ 连续。它在 $t_*$ 左侧为正、右侧为负，且 $a(0)=1$、$a(1)=-1$。由命题 2.2，$s(p(t))=[t,a(t)]_{-1}$ 给出所求截面。

若要求零点在接缝处，取 $a(t)=t(1-t)$。两端都为零，满足 $a(1)=-a(0)$，而内部处处为正。两个端点在圆周上是同一个点，所以只有一个零点。命题 2.2 的异号论证只在端值非零时使用；端值为零时，接缝已经给出了障碍所迫使的零点。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** $\det g_A=-1$，$\det g_B=-6$，所以两个符号都为负。由定义 2.7，$w_1=1+1=0$。取 $F_U$ 和 $F_VD$，则两处新的过渡矩阵分别为 $g_AD,g_BD$，其行列式都为正。这两个标架在交集上代表同一类，因而给出连续取向。

若只把 $g_B$ 换为 $g_BD$，$A$ 上的符号保持为负，$B$ 上却变为正，符号乘积从 $+1$ 变成 $-1$。命题 2.5 说明任何更换标架都保持乘积，所以不可能实现这项改动。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 在命题 2.5 的两条开弧上，分别给 $E,F$ 取标架，再按先 $E$ 后 $F$ 的顺序合成直和标架。若两丛的过渡矩阵分别为 $g_E,g_F$，则直和的过渡矩阵为
$$
\begin{pmatrix}g_E&0\\0&g_F\end{pmatrix}.
$$
它的行列式是 $\det g_E\det g_F$，因此在 $A,B$ 的每一段上，直和的符号位都是两个丛的符号位之和。再把两段的符号位相加，由定义 2.7 得 $w_1(E\oplus F)=w_1(E)+w_1(F)$。

由例 2.6，$w_1(M)=1$ 而乘积线丛的类为 $0$。因此 $M\oplus M$ 的类为 $0$，可取向；$M\oplus(S^1\times\mathbb R)$ 的类为 $1$，不可取向。但在后一个丛中，取 $x\mapsto(0_x,1)$ 就得到处处非零的截面，其中 $0_x$ 是 $M_x$ 的零向量。秩为 $2$ 时，一根非零向量还不足以给整组基指定取向。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 沿 $t\mapsto p(t)$，拉回丛的纤维为 $M_{p(mt)}$，可取连续基向量 $v(t)=[mt,1]_{-1}$。由例 2.1 的等价关系，
$$
v(1)=[m,1]_{-1}=[0,(-1)^m]_{-1}=(-1)^m v(0).
$$
命题 2.8 给出 $w_1(f_m^*M)=m\bmod 2$。

若 $m$ 为偶数，换参数代表 $t\mapsto t+n$ 时，$[mt,1]_{-1}$ 只会乘以 $(-1)^{mn}=1$。因此在 $p(t)$ 处取 $[mt,1]_{-1}$ 给出良定义的连续非零截面，连续性可在例 2.1 的短开弧坐标中检查。若 $m$ 为奇数，丛不可取向；按定义 2.3，线丛的非零截面会给出连续取向，因此这样的截面不存在。这个计算对负整数同样成立；$m=0$ 时截面始终取目标纤维中的 $[0,1]_{-1}$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 由引理 2.4，沿 $p|_{[0,1]}$ 可取一个处处非零的基向量 $e(t)\in L_{p(t)}$。首尾在同一条纤维中，所以有唯一的 $\lambda\in\mathbb R\setminus\{0\}$ 使 $e(1)=\lambda e(0)$。令 $\varepsilon=\operatorname{sgn}\lambda$，并取
$$
v(t)=|\lambda|^{-t}e(t)\qquad(0\le t\le1).
$$
则 $v(1)=\varepsilon v(0)$。用 $v(t+n)=\varepsilon^n v(t)$ 把 $v$ 延到实轴上。端点条件保证相邻区间上的定义吻合，所以延后的 $v$ 连续。

现在定义 $E_\varepsilon\to L$，把 $[t,u]_\varepsilon$ 送到 $u\,v(t)\in L_{p(t)}$。例 2.1 中的等价关系与 $v(t+n)=\varepsilon^n v(t)$ 相容，故映射良定义。它在每条纤维上是线性同构。在短开弧上，以唯一的参数代表 $t$ 给 $E_\varepsilon$ 作坐标，并以 $v(t)$ 给 $L$ 作标架，这个映射在两套坐标中就是恒等映射。因此它是丛同构。由例 2.6 和定义 2.7，两个模型的 $w_1$ 不同，所以 $L$ 不可能同时同构于两者。

若 $w_1(L)=0$，则 $L$ 同构于 $E_{+1}$，可用圆盘上的乘积线丛延拓。若 $w_1(L)=1$，命题 2.9 排除了延拓。因此所求的充要条件是 $w_1(L)=0$，也就是 $L$ 可取向。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 当 $0\le a<1$ 时，对任意 $z\ne0$ 和 $0\le s\le1$，
$$
|z^2+sa\bar z^2|\ge(1-sa)|z|^2>0.
$$
所以原点是孤立零点，且沿小圆可把 $F_a$ 变到 $z^2$。由命题 3.2，指数等于 $r^2e^{2it}$ 的绕数 $2$。

当 $a>1$ 时，改用 $sz^2+a\bar z^2$。它的模至少为 $(a-s)|z|^2>0$，所以原点仍孤立，指数等于 $a\bar z^2$ 在小圆上的绕数 $-2$。

当 $a=1$ 时，写 $z=u+iv$，则 $F_1(z)=2(u^2-v^2)$。两条直线 $u=v$ 和 $u=-v$ 上都是零点，原点不孤立，定义 3.3 不适用。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 在边界上，对 $0\le s\le1$ 有
$$
|F+s(G-F)|\ge |F|-s|G-F|>0.
$$
故 $G$ 在边界无零点，且由命题 3.2，它的边界绕数也是 $k$。若 $G$ 在整个盘上无零点，就可把边界沿半径收缩到圆心，再沿收缩的每条曲线读取 $G$。这给出从边界闭路到常值闭路的非零变形，按命题 3.2 有 $k=0$，矛盾。故盘内至少有一个零点。

若 $G$ 的每个零点都孤立，命题 3.6 的条件已经满足，其指数和就是边界绕数 $k$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 若有这样的 $G$，把外边界收缩到圆心，并沿途读取非零的 $G$，就得到一条到常值闭路的变形。由命题 3.2，$G$ 的外边界绕数为零；它在外边界与 $F$ 相同，所以必要性成立。

反之，设外边界绕数为零。由于 $F$ 在给定圆环上非零，沿圆环改变半径不改绕数，故 $g(t)=F(\rho e^{it})$ 的绕数也是零。由定义 3.1，存在连续角度 $\theta(t)$，满足 $g(t)=|g(t)|e^{i\theta(t)}$ 且 $\theta(0)=\theta(2\pi)$。在 $0<r\le\rho$ 内令 $s=r/\rho$，规定
$$
G(re^{it})=(1-s+s|g(t)|)\,e^{is\theta(t)}.
$$
这个表达式在 $t=0$ 与 $t=2\pi$ 处相接，模始终为正。在 $r=\rho$ 处它等于 $g(t)$，所以可与外侧的 $G=F$ 接起来。由于 $|g|$ 和 $\theta$ 都有界，当 $r$ 趋于零时，表达式一致趋于 $1$，故令 $G(0)=1$ 即得连续无零点的场。最后用 $(1-s)F+sG$ 作变形，其中 $0\le s\le1$。在给定圆环上 $G=F$，所以整个变形都不改动那里。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由式 (3.2)，当 $w\ne0$ 时，
$$
B(w)=-w^2 A(1/w)=-\frac{w(1-w^2)}{1+|w|^2}.
$$
右式在 $w=0$ 也光滑，并取值为零。由于两图在重叠处按坐标微分变换，这就给出整个球面上的光滑切向量场。

北图的分子只在 $z=-1,0,1$ 为零。$z=\pm1$ 处，微分只需对消失的因子 $z^2-1$ 求导，作用于增量 $\xi$ 的结果是
$$
\frac{2z\,\bar z}{1+|z|^2}\,\xi=\xi.
$$
所以两个零点的指数都是 $1$。在 $z=0$ 处，微分为 $\xi\mapsto-\bar\xi$，指数为 $-1$。北图唯一未覆盖的点是南极，即 $w=0$；这里 $DB_0(\xi)=-\xi$，是保取向的可逆实线性映射，所以指数为 $1$。以上均用命题 3.5，四个指数合计为 $2$。

若恰有三个零点且都非退化，命题 3.5 使每个指数为 $1$ 或 $-1$，三个指数的和必为奇数。这与定理 3.8 的指数和为 $2$ 矛盾。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 由 $V(-p)=-V(p)$，零点成对出现。对径映射 $p\mapsto-p$ 反转球面取向：若 $(p,v_1,v_2)$ 的行列式为正，则 $(-p,-v_1,-v_2)$ 的行列式为负。设 $z$ 是 $p$ 附近把 $p$ 送到 $0$ 的正向坐标。在 $-p$ 附近取坐标 $w(q)=\overline{z(-q)}$。对径映射和共轭各反转一次取向，所以 $w$ 是正向坐标。

记两图的复分量为 $A$ 和 $B$。对 $w(q)=\overline{z(-q)}$ 求微分，并用 $-V(q)=V(-q)$，得到
$$
B(w(q))=\overline{dz_{-q}(V(-q))}
=\overline{A(\overline{w(q)})}.
$$
因此沿 $w=re^{it}$ 读取的是 $\overline{A(re^{-it})}$。参数反向与复共轭各使绕数变号，由命题 3.2，两次变号抵消，两个零点的指数相同。

若各零点都非退化，记由两个指数 $1$ 的点组成的对数为 $n_+$，由两个指数 $-1$ 的点组成的对数为 $n_-$。由命题 3.5 和定理 3.8，
$$
2n_+-2n_-=2.
$$
所以零点总数为 $2(n_++n_-)=4n_-+2$，取 $k=n_-$ 即可。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 先给两套骨架截面取单位方向，在每个纤维中用正向旋转比较旧方向与新方向。由于边的两端都固定，这个相对转角从 $0$ 出发，走到另一端必为 $2\pi b(a)$，其中 $b(a)\in\mathbb Z$。固定不动的边上 $b(a)=0$。因此每个面新旧读数的差为 $(\delta b)(\tau)$，与命题 4.8 的有向边计数一致。沿一条允许改动的边，两个相邻面的变化正好抵消。按图的分支加总，$\delta b$ 的和为零。若能补成全局无零截面，每个面的新读数都为零，所以每个分支原来的读数之和必须为零。

反过来，在每个连通分支选一棵生成树和一个根面。从叶面开始，用它到父面的公共边把叶面的读数降到零。命题 4.8 的旋转方式可以达到所需的任意整数变化，并让父面读数加上原先叶面的读数。已经处理过的其他叶面不在这条边两旁，不受影响。逐步推到根，根的读数是原先分支的总和，也为零。单个面的分支不需要转动任何边。最后各面的边界绕数全为零，按命题 4.2 作无零延拓；各延拓沿公共边一致。
</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 外圈的诱导定向是逆时针，内圈的是顺时针。因此外圈贡献 $n$，内圈贡献 $-m$。由命题 4.2，总指标为 $n-m$。无零延拓若存在，总指标必为零，所以 $m=n$。

反过来，若 $m=n$，在 $0\le t\le 2\pi$ 上写
$$
f(t)=\rho_f(t)e^{i\theta_f(t)},\qquad
g(t)=\rho_g(t)e^{i\theta_g(t)},
$$
其中两条幅角连续，两种模长都为正。两条幅角从起点到终点的增量同为 $2\pi m$。令 $\lambda=r-1$，定义
$$
u(re^{it})
=\bigl((1-\lambda)\rho_f(t)+\lambda\rho_g(t)\bigr)
 e^{i((1-\lambda)\theta_f(t)+\lambda\theta_g(t))}.
$$
当 $t$ 从 $0$ 变到 $2\pi$ 时，模长回到原值，指数中的幅角增加 $2\pi m$，所以公式在环带上给出单值连续函数。它在内、外边界分别等于 $f$、$g$，且模长是两个正数的凸组合，故处处非零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 在底边 $u(x,0)=1$；在顶边 $u(x,1)=e^{-2\pi i m x}$，乘上粘合因子 $e^{2\pi i m x}$ 后正好等于底边值，因此截面可以连续拼接。若 $m=0$，它是常截面 $1$。若 $m\ne0$，方程 $1-y=-y e^{-2\pi i m x}$ 两边取模长得到 $y=1/2$，再代回得到 $e^{-2\pi i m x}=-1$。在 $\mathbb R/\mathbb Z$ 中有 $|m|$ 个这样的 $x$，所以零点有限、孤立，且全不在接缝上。

在圆柱的固定标架里用命题 4.2。按 $dx\wedge dy$ 的边界定向，底边正向是 $x$ 增大，顶边正向是 $x$ 减小。底边绕数为零；顶边按 $x$ 增大读得 $-m$，按边界正向读得 $m$。圆柱内的总指标因此为 $m$。粘合不改变任一零点附近的底面定向和纤维标架，故环面上的总指标仍为 $m$，即 $n(E_m)=m$。当 $m=0$ 时已有常截面；当 $m\ne0$ 时，处处非零的截面会使定义 4.5 中的总指标为零，故不存在。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 由命题 4.4，取 $E$ 的一个只有孤立零点的截面 $s$。拉回截面在 $q$ 处取 $s(p(q))$，所以每个零点 $p_0$ 恰好对应 $d$ 个拉回零点。取 $p_0$ 周围足够小的圆盘 $D$，使它在覆叠下分成 $d$ 个圆盘，每个都经 $p$ 保定向地映到 $D$。把 $D$ 上的正向标架拉回，则每个提升圆盘的边界方向图，就是原方向图沿这个保定向映射的复合。按定义 4.1，每个提升零点的指标等于 $\operatorname{ind}_{p_0}(s)$。对所有零点求和，得到 $n(p^*E)=d\,n(E)$。

若拉回丛有处处非零的截面，则 $d\,n(E)=0$。因 $d\ge1$，有 $n(E)=0$；由定义 4.7 得 $e(E)=0$，再由命题 4.8 得原丛也有处处非零的连续截面。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 用同一个只有孤立零点的截面比较。只反转底面定向时，小圆的正向反转，纤维坐标不变，因此定义 4.1 中每个绕数取负。只反转纤维定向时，小圆的方向不变，而原来的正向标架 $(v_1,v_2)$ 可换成新定向下的正向标架 $(v_1,-v_2)$。箭头的复坐标因此变成原坐标的共轭，绕数也取负。两种定向同时反转，两个负号抵消。由定义 4.5，前两种改动使欧拉数变号，第三种使欧拉数不变。

取两个同样定向的环面。在第一个上取 $E_1$，在第二个上取同一个丛但反转纤维定向。由练习 4.3 及上述变号规则，两个分支的欧拉数分别是 $1$ 和 $-1$。它们的和为零，但若整个丛有处处非零的截面，限制到第一个分支便会使那里的欧拉数为零，与 $n(E_1)=1$ 矛盾。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 命题 5.2 给 $\deg K^*=-2$，所以
$$
\deg\bigl(L^{\otimes3}\otimes(K^*)^{\otimes2}\bigr)=3(-5)+2(-2)=-19.
$$
如果它同构于 $A^{\otimes3}$，次数须为 $3\deg A$，但 $-19$ 不是 $3$ 的倍数，所以没有根。第二个丛的次数为 $4(-5)+2(-2)=-24$，根的次数必须为 $-8$。定理 5.3 保证存在光滑线丛 $A$ 有次数 $-8$，其三次张量幂的次数正为 $-24$，因此同构到第二个丛。任何两个根的次数都为 $-8$，再用定理 5.3，它们光滑同构。这里的唯一性是同构类唯一，不是选定的同构映射唯一。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 对 $v\in S_p^\perp$，定义 $\Phi_p(v)$ 为线 $S_p$ 上的线性泛函 $\ell\mapsto\det(\ell,v)$，其中行列式取平凡 $\mathbb C^2$ 丛的标准基。它对 $v$ 复线性，若 $v\ne0$，任何非零 $\ell\in S_p$ 都与 $v$ 线性无关，故泛函非零。这样得到的 $\Phi:S^\perp\to S^*$ 在局部标架中系数光滑且非零，故为光滑同构。由例题 5.4，$\deg S^\perp=\deg S^*=1$。

另一方面，逐纤维的加法 $(u,v)\mapsto u+v$ 把 $S\oplus S^\perp$ 光滑同构到平凡 $\mathbb C^2$ 丛；逆是两项正交投影，投影在局部单位标架中光滑。再沿 $\Phi$ 把 $S^\perp$ 换成 $S^*$，可知 $S\oplus S^*$ 确实光滑平凡。这里给出的是整个直和丛的显式同构，不只是其行列式丛有一个非零截面。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 写 $k=m+n$。若 $v$ 是一条线的非零向量，$v^{\otimes k}$ 张成该线的 $k$ 次张量幂，在其上把泛函的值规定为 $P(v)$ 就决定一个线性泛函。改用 $cv$ 时，输入 $v^{\otimes k}$ 和输出 $P(v)$ 都乘以 $c^k$，故规定与非零生成元无关。这就是 $(S^*)^{\otimes k}$ 的逐纤维截面。

在 $z$ 图，取 $e_0=(1,z)$，有 $P(e_0)=z^n$，是相对于 $(e_0^*)^{\otimes k}$ 的系数；在 $w$ 图，$e_1=(w,1)$ 给 $P(e_1)=w^m$。这些函数光滑，且按重叠区的转换律相合：$P(e_1)=z^{-k}P(e_0)=z^{-m}$。 因此零点恰为 $[1:0]$ 与 $[0:1]$，沿各自复坐标的正向小圆，归一化系数的绕数分别为 $n$ 与 $m$。总指标 $m+n$ 与命题 5.2 由 $\deg S^*=1$ 算出的次数相同。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 当 $d\ge1$ 时，给定公式在不同时为零的齐次坐标上良定，因为同时乘 $c\ne0$ 只会使两个输出坐标同乘 $c^d$。两个标准图的原像仍各是同名的图；在 $z$ 图上的目标坐标为 $z^d$。例题 5.4 的标架关系 (5.4) 在拉回后变成 $e'_1=z^{-d}e'_0$，恰是 $S^{\otimes d}$ 的标架关系。把两图中的相应标架成对相送，重叠处相合，因此得到光滑复线性同构，次数为 $-d$。

若再复共轭，目标坐标成为 $\bar z^d$，标架关系变为 $e'_1=\bar z^{-d}e'_0$，与共轭丛 $\overline{S^{\otimes d}}$ 的关系相同。由命题 5.2 次数为 $d$。也可在 $|z|=1$ 上直接看出 $\bar z^{-d}=e^{id\theta}$，其绕数是正 $d$，与原来的负 $d$ 相反。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 记 $k=|m|$，选互不相同的 $a_1,\dots,a_k$ 满足 $|a_j|<1/4$。取光滑径向截断 $\eta(r)\in[0,1]$，在 $r\le1/3$ 时等于 $1$，在 $r\ge2/3$ 时等于 $0$。另取正径向函数 $b(r)$，在 $r\le1/3$ 时为 $1$、在 $r\ge1$ 时为 $r^{-k}$。在 $U$ 上令
$$
Q(z)=b(|z|)\prod_{j=1}^k \bigl(z-\eta(|z|)a_j\bigr).
$$
$r$ 在原点虽不光滑，但这里两个径向函数都在原点附近常值，所以 $Q$ 光滑。$|z|<1/3$ 时，$Q=\prod_j(z-a_j)$；在 $|z|\ge1/3$ 时，有 $|\eta(|z|)a_j|\le |a_j|<|z|$，没有新零点。因此零点恰为这些 $a_j$，每个都是简单根。对 $m>0$ 取 $u_U=Q$，对 $m<0$ 取 $u_U=\overline Q$；当 $|z|\ge1$ 时对应 $u_U=(z/|z|)^m$，恰与原来的 $u_V=1$ 拼接。对于 $Q$，零点处导数是乘以非零复数，作为实线性映射的行列式为正；对 $\overline Q$ 再加一次复共轭，行列式为负。由第三章命题 3.5，每个零点的指标分别是 $+1$ 或 $-1$，均非退化。

对任一零点全非退化的截面，零点集在紧曲面中闭且离散，因而有限。设其零点数为 $N$，每个指标是 $\pm1$；由 $\deg L=m$ 和第四章的总指标公式，$|m|\le N$。定理 5.3 已证明任意同次数线丛同构于所用圆盘模型，光滑线性同构保留零点及其非退化性。所以这里不只是构造了某个丛的例子，也在给定的 $L$ 上达到了下界。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 因 $m$ 为整数，$g=e^{i(m\theta+\lambda\sin\theta)}$ 在角度改变 $2\pi$ 时不变，故定义环上的光滑单位函数。用式 (6.3)，
$$
A_{e'}-A_e=\omega(g)=(m+\lambda\cos\theta)\,d\theta=m\,d\theta+\lambda\,d(\sin\theta).
$$
虽然 $\theta$ 未必全局单值，$d\theta$ 是全局一形式：在局部角度的共同区域，角度只相差常数。右边外微分为零，所以曲率没有改变。沿任一正向绕圆心一周的同心圆，积分为 $2\pi m$。若这个差是某个单值实函数的微分，沿闭路的积分须为零，所以 $m=0$。若 $m=0$，它就是单值函数 $\lambda\sin\theta$ 的微分，确为恰当形式。由此也看见「它局部是微分」不等于「在整环上是微分」。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 设 $s=u_U e_U=u_V e_V$。由 $u_U=(z/|z|)^m u_V$，知 $e_V=(z/|z|)^m e_U$；在重叠环带因此要求 $A_V=A_U+m\,d\theta$。此处 $r>1$，$\chi=1$，所给两式确满足转换律。在 $U$ 的原点附近 $A_U$ 本身为零，故那里也光滑。于是命题 6.1 给出全局酉联络。$V$ 上曲率为零，$U$ 上的第一陈形式是 $\Theta=(m/2\pi)\chi'(r)\,dr\wedge d\theta$，其支集留在过渡环内侧、远离盘心。在正向极坐标中，
$$
\int_M\Theta=\frac{m}{2\pi}\int_0^{2\pi}\int_0^1\chi'(r)\,dr\,d\theta
=m\,[\chi(1)-\chi(0)]=m.
$$
这与定理 5.3 所取截面在盘心的指标一致；负 $m$ 也按同一公式计算，不需要另换曲面方向。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 记 $e_{x,y}$ 为代表 $(x,y,1)$ 所定的标架。胶合关系给 $e_{x+1,y}=e_{x,y}$、$e_{x,y+1}=e^{2\pi imx}e_{x,y}$。两种平移的转换彼此一致，因为 $e^{2\pi im(x+1)}=e^{2\pi imx}$。因此在整个平移重叠中，式 (6.3) 要求 $A(x+1,y)=A(x,y)$、$A(x,y+1)=A(x,y)+2\pi m\,dx$，其中左边通过平移拉回到 $(x,y)$ 的坐标。$A=2\pi m y\,dx$ 在整个覆盖平面上满足这两式；迭代也满足所有整数平移，于是确实在环面丛上定义了光滑联络。不只是恰在 $y=0,1$ 的值可以匹配。

在覆盖平面上，$dA=2\pi m\,dy\wedge dx$，所以 $\Theta=-dA/(2\pi)=m\,dx\wedge dy$，是平移不变的全局形式。在定向基本方形上的积分为 $m$，由定理 6.4 得 $\deg E_m=m$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** $dx,dy$ 是由平面上的同名平移不变形式降下来的。$a,b$ 常数，故 $dA=0$，曲率为零。把路提升为 $(x(t),y(t))$，在全局标架中写 $s(t)=u(t)e(\gamma(t))$。按 (6.2)，平行移动满足 $u'+i(a\dot x+b\dot y)u=0$，其解为
$$
u(t)=u(0)\exp\bigl(-i(a(x(t)-x(0))+b(y(t)-y(0)))\bigr).
$$
所以闭路的终始系数比为 $e^{-i(ak+b\ell)}$；初值为零时仍有同样的乘子关系，虽不再取比值。

若可换 $e'=g e$ 使 $A_{e'}=0$，则 $\omega(g)=-A$。对两个坐标圆积分，左边的积分都是连续角增量，属于 $2\pi\mathbb Z$，所以 $a,b$ 都须为 $2\pi$ 的整数倍。反之在此条件下，$g(x,y)=e^{-i(ax+by)}$ 在两个坐标的整数平移下不变，定义全局单位函数，且 $\omega(g)=-A$，故确能归零。例如 $a=\pi$、$b=0$ 时，曲率仍为零，但沿 $x$ 坐标圆平行移动会乘以 $-1$，不能由全局换标架消去。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 整数矩阵把整数格送入整数格，所以给定映射确实降到环面。写 $(x',y')=B(x,y)$。用练习 6.3 得出的 $\Theta=m\,dx'\wedge dy'$ 和拉回的联络，
$$
\Theta_{f_B^*\nabla}=f_B^*\Theta=m\,\det B\,dx\wedge dy.
$$
这因为拉回的两个一形式分别是 $b_{11}dx+b_{12}dy$ 与 $b_{21}dx+b_{22}dy$，外积系数为 $b_{11}b_{22}-b_{12}b_{21}$。在标准定向的单位方形上积分，得 $\deg(f_B^*E_m)=m\det B$。若 $\det B=0$，拉回的两个一形式线性相关，故第一陈形式为零，次数为零，结论不要求 $f_B$ 是覆叠映射。若行列式为负，线性映射反定向，定向面积形式的拉回带负号，次数相应变号。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 对平凡复三维丛，$P(E)=B\times\mathbb{CP}^2$；重言对偶线从第二因子拉回，所以 $\xi$ 也是该因子的正超平面类的拉回。由 $\mathbb{CP}^2$ 的上同调环，$\xi^3=0$。因此 (7.4) 变成
$$
0=\pi^*c_1(E)\xi^2+\pi^*c_2(E)\xi+\pi^*c_3(E).
$$
$1,\xi,\xi^2$ 是底空间系数上的自由基，每个系数必须单独为零，故三个陈类全为零。这个推论用的只是基的自由性；$H^2(B),H^4(B),H^6(B)$ 可以含很多非零类。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 在旗丛上把 $E$ 分裂成根为 $x_1,x_2,x_3$ 的三条线；按 (7.2)，张量后的根是 $x_i+\ell$，对偶的根是 $-x_i$。展开基本对称多项式得到
$$
\begin{aligned}
c_1(E\otimes L)&=c_1(E)+3\ell,\\
c_2(E\otimes L)&=c_2(E)+2\ell c_1(E)+3\ell^2,\\
c_3(E\otimes L)&=c_3(E)+\ell c_2(E)+\ell^2c_1(E)+\ell^3 .
\end{aligned}
$$
二次项中每个 $x_i\ell$ 出现两次，三次项中挑一个 $\ell$、两个 $\ell$ 或三个 $\ell$ 分别产生所列三种修正。对偶有 $c_i(E^*)=(-1)^i c_i(E)$，因为每个 $i$ 次基本对称单项都取 $i$ 个根。旗丛拉回单射，故这些等式在原底空间已成立。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** $a^2=b^2=0$，$ab$ 是两因子正定向的顶维生成元。总陈类为
$$
(1+2a+b)(1-a+3b)=1+(a+4b)+5ab.
$$
在 $P(E)$ 上省略 $\pi^*$ 写成
$$
\xi^2=-(a+4b)\xi-5ab .
$$
乘 $\xi$ 后再用一次关系，得
$$
\xi^3=\bigl((a+4b)^2-5ab\bigr)\xi+5ab(a+4b)=3ab\,\xi .
$$
这里 $(a+4b)^2=8ab$，最后的基底项含 $a^2b$ 或 $ab^2$，所以全为零。这个消元保留了 $\xi$ 基下的系数；不能把 $\xi$ 也看成底面类，并用底面无六次上同调来把 $\xi^3$ 删去。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** $k$ 个处处线性无关的截面给出一条平凡复秩 $k$ 子丛；选 Hermitian 内积取正交补，得 $E\cong\underline{\mathbb C}^{\,k}\oplus Q$，其中 $\operatorname{rank}_{\mathbb C}Q=r-k$。第一项总陈类为 $1$（同练习 7.1），由 (7.6) 得 $c(E)=c(Q)$，故高于 $r-k$ 的陈类为零。题给的 $E$ 明显有一条平凡直和项，所以至少有一个无零截面。又 $c_2(E)=-h^2\ne0$，若有两个处处独立截面，余下复秩只有一，按刚证明的结论应有 $c_2(E)=0$，矛盾。所以最多恰有一个。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 将两个丛同时拉到共同分裂空间，分别写根为 $x_i,y_j$。$\operatorname{Hom}(E,G)\cong E^*\otimes G$ 的各条线的根是 $y_j-x_i$，所以
$$
c_1(\operatorname{Hom}(E,G))=\sum_{i,j}(y_j-x_i)=r\,c_1(G)-s\,c_1(E).
$$
对于秩二 $E$，令 $w=x_1-x_2$。$\operatorname{End}(E)$ 的四根是 $0,0,w,-w$，故总陈类为 $1-w^2$。又
$$
-w^2=-(x_1+x_2)^2+4x_1x_2=4c_2(E)-c_1(E)^2.
$$
因此第一、第三、第四陈类全为零，第二陈类为上式所列。以上对称表达式均经单射拉回验证，所以不需要在原空间上逐条找到线丛。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 按行列式展开，有 $C_1=\alpha+\delta$、$C_2=\alpha\wedge\delta-\beta\wedge\bar\beta$。按迹公式，
$$
\operatorname{tr}(\Theta^2)=\alpha^2+\delta^2+
                  \beta\wedge\bar\beta+\bar\beta\wedge\beta
=\alpha^2+\delta^2+2\beta\wedge\bar\beta .
$$
另一方面 $(\operatorname{tr}\Theta)^2=\alpha^2+\delta^2+2\alpha\wedge\delta$。作差除以二，和行列式结果一致。取 $\beta=0$、$\alpha=dx_1\wedge dx_2+dx_3\wedge dx_4$、$\delta=-\alpha$，得 $C_1=0$，而 $C_2=-2\,dx_1\wedge dx_2\wedge dx_3\wedge dx_4$，不为零。它说明矩阵的迹不能代替两个独立方向上的曲率乘积。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 写 $p_{1,\tau}=\operatorname{tr}\Theta_\tau$、$p_{2,\tau}=\operatorname{tr}(\Theta_\tau^2)$。(8.3) 的逐时刻等式给 $\dot p_{1,\tau}=d\operatorname{tr}B$、$\dot p_{2,\tau}=2d\operatorname{tr}(B\wedge\Theta_\tau)$。由 (8.5)，
$$
\frac{d}{d\tau}C_2(\nabla_\tau)
=p_{1,\tau}\wedge d\operatorname{tr}B-d\operatorname{tr}(B\wedge\Theta_\tau)
=d\bigl(p_{1,\tau}\wedge\operatorname{tr}B-\operatorname{tr}(B\wedge\Theta_\tau)\bigr).
$$
末步用了 $p_{1,\tau}$ 闭，且其次数为偶。故把括号内的三形式对 $\tau\in[0,1]$ 积分，就是所求全局原函数：所有项都通过共轭不变的迹拼成。恰当形式只保证上同调类为零，原函数的外微分完全可能不在每点消失；下一题就是一个例子。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 因为联络形式对角，$\Gamma\wedge\Gamma=0$，所以 $\Theta$ 的对角项为 $-da_1/(2\pi)$ 与 $-da_2/(2\pi)$。相乘得
$$
C_2=\cos(2\pi x_1)\cos(2\pi x_3)\,
 dx_1\wedge dx_2\wedge dx_3\wedge dx_4.
$$
它在例如 $x_1=x_3=0$ 处非零。定义周期性三形式
$$
T=\frac{\sin(2\pi x_1)}{2\pi}\cos(2\pi x_3)\,
  dx_2\wedge dx_3\wedge dx_4 .
$$
微分时对 $x_3$ 求导的项又含 $dx_3$ 因而为零，对 $x_1$ 的项正给 $dT=C_2$。所以闭环面上的积分为零；也可直接在单位基本立方体上积分，两个余弦在各自整周期上的积分都是零。非零的局部曲率没有让平凡丛得到非零陈数。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 将三维环境复空间换成 $\mathbb C^4$，例题的图像坐标同样给 $T_{[\ell]}\mathbb{CP}^3=\operatorname{Hom}(\ell,\mathbb C^4/\ell)$，而 $\operatorname{Hom}(S,\underline{\mathbb C}^4)$ 是四份 $H$。短正合列的核依旧是平凡线，所以
$$
c(T\mathbb{CP}^3)=(1+h)^4=1+4h+6h^2+4h^3
$$
在 $h^4=0$ 的环中成立。定理 8.2 把 $C_1^3,C_1\wedge C_2,C_3$ 的上同调类依次给为 $64h^3,24h^3,4h^3$ 的实系数像。按复定向 $\langle h^3,[\mathbb{CP}^3]\rangle=1$，故三个积分为 $64,24,4$；换联络不会改变它们。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 对偶联络对恒等配对遵守乘积法则，所以 $\Gamma^\vee=-\Gamma^{\mathsf T}$。对两个矩阵一形式因子转置时，逐项交换两个一形式要多一个负号，即 $(\Gamma^{\mathsf T}\wedge\Gamma^{\mathsf T})=-(\Gamma\wedge\Gamma)^{\mathsf T}$。于是
$$
F^\vee=-d\Gamma^{\mathsf T}+\Gamma^{\mathsf T}\wedge\Gamma^{\mathsf T}
      =-F^{\mathsf T}.
$$
规范化后同样 $\Theta^\vee=-\Theta^{\mathsf T}$。因 $\Theta$ 的各项是偶数次形式，
$$
\det(I+z\Theta^\vee)=\det(I-z\Theta)=\sum_j(-1)^j z^j C_j(E,\nabla).
$$
得到 $C_j(E^*,\nabla^\vee)=(-1)^j C_j(E,\nabla)$。直和联络的总式是 $P(z)P(-z)$，其中 $P(z)=\det(I+z\Theta)$。它在 $z$ 反号时不变，所以所有奇数序号恒为零，包括第一项；第二项是 $2C_2(E,\nabla)-C_1(E,\nabla)^2$。这些是特定直和联络下的形式级等式，而不只是上同调中的等式。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** Whitney 公式的二次部分给
$$
p_1(E\oplus G)=p_1(E)+p_1(G)-c_1(E_{\mathbb C})c_1(G_{\mathbb C}).
$$
最后一项通常只有二倍为零，不能径直丢掉。对 $\gamma$，$p_1(\gamma)=0$，而 $c_1(\gamma_{\mathbb C})=x$。故 $p_1(\gamma\oplus\gamma)=-x^2$，由例题 9.3 非零；平凡实线的复化的第一陈类为零，故 $p_1(\gamma\oplus\mathbb R)=0$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 两条线的实欧拉类分别为 $a+b$ 与 $a-b$，按直和定向
$$
e(E)=(a+b)(a-b)=a^2-b^2.
$$
每条的复化根是一对相反数，故没有奇编号陈类，整数直和公式可用：
$$
p_1(E)=(a+b)^2+(a-b)^2=2(a^2+b^2),\qquad
p_2(E)=(a+b)^2(a-b)^2=(a^2-b^2)^2.
$$
在此底空间 $a^3=b^3=0$，故 $p_2(E)=-2a^2b^2$。该式恰等于 $e(E)^2$，与定理 9.4 一致；这里的平方是杯积，不是非负实数的平方。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 用 $h^5=0$ 在 $(1+h^2)^5$ 中只留有效项，得到 $p_1=5h^2$、$p_2=10h^4$。所以 $p_1^2=25h^4$。标准复定向下 $\langle h^4,[\mathbb{CP}^4]\rangle=1$，两个特征数分别为 $25$、$10$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 对实秩六的正向基 $(e_1,\ldots,e_6)$，直和次序为 $(e_1,\ldots,e_6,ie_1,\ldots,ie_6)$，复定向的次序为 $(e_1,ie_1,\ldots,e_6,ie_6)$。把后半组逐个挪到对应位置需要 $5+4+3+2+1=15$ 次交换，符号为负。于是按复定向的欧拉类为 $c_6(E_{\mathbb C})=-e(E)^2$，按定义 $p_3(E)=-c_6(E_{\mathbb C})=e(E)^2$。反转 $E$ 的定向，只使 $e(E)$ 变号；复化的复结构、它的陈类和 $p_3$ 都不依赖实丛定向，也与 $e(E)^2$ 不改变相符。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 每一斜对称块的平方在两个对角位置都等于 $-\omega_j\wedge\omega_j$，所以式 (9.4) 为
$$
\frac{\omega_1\wedge\omega_1+\omega_2\wedge\omega_2}{4\pi^2}.
$$
若取每个块的正向基 $(e_1,e_2)$，复结构以 $Je_1=e_2$ 定义，则该块的曲率在复线标架中为 $i\omega_j$，归一化的第一陈形式为 $-\omega_j/(2\pi)$。其类正是对应实平面丛欧拉类的实系数像。故上式的类是两条欧拉类平方的和，与 $p_1$ 在这两个实化线丛上具有整数直和公式相容。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 逐次用式 (10.2) 比较系数，先有 $s_1=c_1$、$s_2=c_1s_1-2c_2$、$s_3=c_1s_2-c_2s_1+3c_3$。四次的递推为
$$
s_4=c_1s_3-c_2s_2+c_3s_1-4c_4
=c_1^4-4c_1^2c_2+2c_2^2+4c_1c_3-4c_4.
$$
除以 $24$ 得 $\mathrm{ch}_4$。对实丛复化，$c_1=c_3=0$ 在有理系数中成立，$c_2=-p_1,c_4=p_2$，代入得 $(p_1^2-2p_2)/12$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 二者秩都为二，第一陈类都为 $a+b$（$F$ 用第一陈类的张量加法）。此底空间 $a^2=b^2=0$、$ab$ 非零，所以
$$
\mathrm{ch}(E)=e^a+e^b=2+a+b,\qquad
\mathrm{ch}(F)=e^{a+b}+1=2+a+b+ab .
$$
它们的差是四次类 $ab$。因陈特征在同构下不变，秩和第一陈类相同在此不足以判定这两个向量丛同构。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 在 $\mathbb{CP}^2$ 上 $h^3=0$，故 $\mathrm{ch}(\eta)=e^h-1=h+\tfrac12h^2$。用环同态相乘，
$$
\mathrm{ch}(\eta^2)=\bigl(h+\tfrac12h^2\bigr)^2=h^2,\qquad
\mathrm{ch}(\eta^3)=0.
$$
最后的等式只把 $\eta^3$ 放进陈特征的核。本章没有建立整 $K^0(\mathbb{CP}^2)$ 上的单射性或该元素的消失，因此单凭这个读数不能推出 $\eta^3=0$；例题 10.4 也说明这样的推论一般会失败。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 写 $h=c_1(H)$。复切丛满足 $T\mathbb{CP}^3\oplus\mathbb C\cong H^{\oplus4}$，所以
$$
\mathrm{ch}(T\mathbb{CP}^3)=4e^h-1
=3+4h+2h^2+\tfrac23h^3,
$$
依次是次数 $0,2,4,6$ 的分量，高次为零。因 $\langle h^3,[\mathbb{CP}^3]\rangle=1$，最高分量的积分为 $2/3$。陈特征的分量是有理类，积分不必是整数。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 各定向平面丛通过正向四分之一转具有复线结构，第一陈类为 $u_i$，复化后得到两条相反根 $u_i,-u_i$。因此到八次为止，
$$
\mathrm{ch}((E_1\oplus E_2)_{\mathbb C})
=e^{u_1}+e^{-u_1}+e^{u_2}+e^{-u_2}
=4+(u_1^2+u_2^2)+\frac{u_1^4+u_2^4}{12}.
$$
每组根没有奇项，所以整数上 $p_1=u_1^2+u_2^2$、$p_2=u_1^2u_2^2$。代入式 (10.6)，四次项恰为 $p_1$，八次项因交叉项抵消而是 $(u_1^4+u_2^4)/12$。

</div>
