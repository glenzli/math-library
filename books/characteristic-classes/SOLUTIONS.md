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

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 底环为 $\mathbb F_2[a,b]/(a^3,b^3)$，其中 $a,b$ 各次为一。直和已分裂，故 (11.3) 的关系是 $(u+a)(u+b)=u^2+(a+b)u+ab=0$（省略底类的拉回符号）。整个射影丛环就是在底环上添 $u$ 再除去这条首一关系：按 (11.2)，每个类以 $1,u$ 作基唯一写出，所以没有别的线性关系。底类 $ab$ 本来非零，拉回 $p^*$ 因为基中含 $1$ 而单射，故在新环上仍不为零。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 记 $a=a(\gamma)$，在 $\mathbb F_2[a]/(a^3)$ 中有 $w(\gamma\oplus\gamma)=(1+a)^2=1+a^2$。因此 $w_1=0$，行列式线丛方向类为零，可以选定向；也可直接看到 $\gamma\otimes\gamma$ 由度量平凡化。另一方面 $w_2=a^2\ne0$，而它等于模二 Euler 类。无零截面应使这个顶类为零，故不存在。这说明“可定向”并没有解决连续地选一个非零向量的要求。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 在一点代表直线 $\ell$ 附近，将相邻直线写为从 $\ell$ 到 $\ell^\perp$ 的小线性映射的图，故切丛是 $\operatorname{Hom}(\gamma,\gamma^\perp)$。添上由恒等端同态生成的平凡线丛 $\operatorname{Hom}(\gamma,\gamma)$，就合成 $\operatorname{Hom}(\gamma,\underline{\mathbb R}^{n+1})$；有度量时 $\gamma^*\cong\gamma$，故这是 $(n+1)\gamma$。于是切丛总类为 $(1+a)^{n+1}$，其中 $a^{n+1}=0$。当 $n=2^s-1$ 时，模二二项式给 $(1+a)^{2^s}=1+a^{2^s}=1$。当 $n=2^s$ 时，乘积 $(1+a)(1+a^{2^s})$ 截去超维项后为 $1+a+a^{2^s}$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 复图坐标下 $T\mathbb{CP}^n=\operatorname{Hom}_{\mathbb C}(\gamma,\gamma^\perp)$，加上 $\operatorname{Hom}_{\mathbb C}(\gamma,\gamma)$ 这一平凡复线后就是 $(n+1)\gamma^*$。Whitney 公式给 $c(T\mathbb{CP}^n)=(1+h)^{n+1}$。推论 11.3 使实切丛 $w=(1+\bar h)^{n+1}$，其中 $\bar h$ 的次数为二，所有奇次类为零。故 $w_2=(n+1)\bar h$，顶类 $w_{2n}=\binom{n+1}{n}\bar h^n=(n+1)\bar h^n$，都按模二取系数。$n$ 偶时各为相应非零幂，$n$ 奇时它们均消失。只算这两个值不代表所有中间偶次类也一并消失。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 在实旗丛上设两条分裂线的方向类为 $a,b$。张量 $L$ 后两方向类分别加 $t$，所以一次类之和成为 $(a+t)+(b+t)=a+b$。二次类之积成为 $(a+t)(b+t)=ab+(a+b)t+t^2$。由旗丛拉回单射得到原空间上的两条公式。一次类没有改变，却可能因 $t^2$ 或混合项改变二次类；例如 $E$ 为平凡二平面，取 $L=\gamma$ 于 $\mathbb{RP}^2$，一次类前后都是零，而张量以后 $w_2=a(\gamma)^2$ 非零，出现了无零截面的阻碍。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 单位向量 $x\in S^n$ 唯一决定一条实直线 $\mathbb Rx$，从而给 $S^n$ 到 $S(\gamma)$ 的同胚；投影是反点双覆盖。设 $a=w_1(\gamma)$。Gysin 列中相关的乘法为 $H^{j-1}(\mathbb{RP}^n;\mathbb F_2)\xrightarrow{\smile a}H^j(\mathbb{RP}^n;\mathbb F_2)$，因为秩为一。对 $1\le j\le n$ 此乘法是同构，因为底环为 $\mathbb F_2[a]/(a^{n+1})$。因此中间维 $1\le j<n$ 的球丛群为零：前面的乘法满射，后面的乘法单射。$j=0$ 时得到 $\mathbb F_2$；$j=n$ 时前一乘法仍满射、后一底群目标为零，故球丛顶群也是 $\mathbb F_2$；更高阶全零。恰符合球面。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $\smile e$ 从 $H^0(S^2)=\mathbb Z$ 到 $H^2(S^2)=\mathbb Z$ 就是乘以 $m$，而 $H^1$ 与 $H^3$ 的底空间群都是零。故 (12.2) 给 $H^0(S(E))=\mathbb Z$，$H^1(S(E))=\ker(m:\mathbb Z\to\mathbb Z)$、$H^2(S(E))=\operatorname{coker}(m:\mathbb Z\to\mathbb Z)$，以及 $H^3(S(E))=\mathbb Z$。当 $m=0$ 时前两个中间群各是 $\mathbb Z$；当 $m\ne0$ 时一阶为零，二阶为 $\mathbb Z/|m|\mathbb Z$。对 $TS^2$，由 Poincaré–Hopf 有 $m=2$，故二阶群为 $\mathbb Z/2\mathbb Z$。这也和单位切丛是 $\mathrm{SO}(3)\cong\mathbb{RP}^3$ 一致：给单位点和单位切向量等价于给一副正交标架。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 因秩是二，(12.2) 在 $j=2n+1$ 处把 $\pi_!$ 写成从 $H^{2n+1}(S^{2n+1})$ 到 $H^{2n}(\mathbb{CP}^n)$。前一项 $H^{2n+1}(\mathbb{CP}^n)$ 和后一项 $H^{2n+2}(\mathbb{CP}^n)$ 都因维数是零，故它单射且满射，送顶次生成元到 $\pm h^n$。相反，$\pi^*$ 在底空间顶次的目标是 $H^{2n}(S^{2n+1})=0$，因此是零映射；从 Gysin 列来看，这个核恰来自前一阶乘以 $-h$ 所覆盖的整个顶次底群。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 平凡线因子给单位球丛一个截面 $s$：取每根纤维该方向的指定单位向量。因 $\pi\circ s=\operatorname{id}_B$，$s^*\pi^*=\operatorname{id}$，所以 $\pi^*$ 单射且 $s^*$ 是加法左逆。也正因有此非零截面，$e(E)=0$；于是 (12.2) 给
$$
0\to H^j(B;\mathbb Z)\xrightarrow{\pi^*}H^j(S(E);\mathbb Z)
 \xrightarrow{\pi_!}H^{j-r+1}(B;\mathbb Z)\to0.
$$
限制 $\pi_!$ 到 $\ker s^*$ 是同构：任何原像可减掉 $\pi^*s^*$ 部分而落在此核中，同像的两份此核元素之差既在 $\operatorname{im}\pi^*$ 又在 $\ker s^*$，只能为零。因此 $H^j(S(E))\cong H^j(B)\oplus H^{j-r+1}(B)$ 作为加法群；尚未由此指定后一个分量里两个类的杯积。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 对角处的环境切空间是 $T_p\Sigma_g\oplus T_p\Sigma_g$，对角线切空间是 $(v,v)$。商映射 $(v,w)\mapsto w-v$ 的核是对角，故法丛同构于 $T\Sigma_g$；用第二因子子空间 $(0,w)$ 代表商类。由原曲面正基 $v_1,v_2$ 组成对角切基 $(v_i,v_i)$，再放法基 $(0,v_i)$，与积的标准排列相比是对角块均为 $I$ 的三角变换，行列式为 $1$，故同构保持所需定向。于是 (12.3) 与 Poincaré–Hopf 给自交数 $\langle e(T\Sigma_g),[\Sigma_g]\rangle=\chi(\Sigma_g)=2-2g$。

</div>

<div data-mb-solution="ch12-ex06-answer" data-mb-for="ch12-ex06">

**解 12.6。** 在 $L$ 的坐标 $x$ 与平凡线的坐标 $y$ 上，$S(E)$ 是 $[0,1]\times S^1$ 按 $(1,x,y)\sim(0,-x,y)$ 粘接的空间，即圆周反射的映射环面，亦即 Klein 瓶。$\mathfrak o_E$ 与 $\mathfrak o_L$ 相同，因为直和增加的定向平凡线不改变回返符号。向量 $(0,1)$ 给处处非零截面，故 $e_{\mathfrak o}(E)=0$。在式 (12.8) 中取 $\mathcal L=\underline{\mathbb Z}$、$r=2$，得到短正合列
$$
0\to H^j(S^1;\mathbb Z)\xrightarrow{\ \pi^*\ }H^j(S(E);\mathbb Z)
\xrightarrow{\ \pi_!\ }H^{j-1}(S^1;\mathfrak o_L)\to0.
$$
右侧只在 $j=2$ 时非零，为 $\mathbb Z/2$，左侧只在 $j=0,1$ 时非零，为 $\mathbb Z$。所以 $H^0,H^1$ 各为 $\mathbb Z$，$H^2=\mathbb Z/2$，更高次为零。

</div>

<div data-mb-solution="ch12-ex07-answer" data-mb-for="ch12-ex07">

**解 12.7。** $\gamma\oplus\gamma$ 的过渡矩阵将同一个非零标量重复两次，行列式是它的平方，始终为正。两因子的取向系统按式 (12.4) 自然相消。式 (12.7) 把所求杯方识别为这一有定向平面丛的整数欧拉类。记 $a=w_1(\gamma)$，它是 $\mathbb{RP}^2$ 的模二一次生成元，因为拉到 $\mathbb{RP}^1$ 给 Möbius 线丛。模二上同调环为 $\mathbb F_2[a]/(a^3)$，故由命题 12.6，杯方的模二约化为 $a^2\ne0$。另一方面，$\mathbb{RP}^2$ 标准胞腔的整数上链在一次到二次之间乘二，给 $H^2(\mathbb{RP}^2;\mathbb Z)=\mathbb Z/2$。所以这个杯方是唯一非零的整数类。

</div>

<div data-mb-solution="ch12-ex08-answer" data-mb-for="ch12-ex08">

**解 12.8。** 底圆走一圈在 $f_m$ 下得到绕行 $m$ 次的闭路，因此拉回丛的回返符号为 $(-1)^m$。若 $m$ 偶数，取向系统平凡，拉回线丛可取全局单位截面，欧拉类为零。若 $m$ 奇数，则取向系统仍是变号系统，例题 12.8 的胞腔计算给扭曲整数一次群 $\mathbb Z/2$。其模二约化为 $w_1(f_m^*L)=f_m^*w_1(L)$，在底圆生成路上取值 $m\bmod2=1$。所以扭曲欧拉类为非零生成元。这个判据同时包括负绕行和常值映射。

</div>

<div data-mb-solution="ch12-ex09-answer" data-mb-for="ch12-ex09">

**解 12.9。** $D(L)$ 回缩到底圆，$S(L)$ 也是一条圆。两者的零次普通整数群间的限制是同构。一次的限制，经圆盘丛回缩识别为二重覆盖 $S(L)\to S^1$ 对一次上同调的拉回，即乘二（生成元若独立取向则可能差一个负号）。对的长正合列于是给出
$$
0\longrightarrow H^1(D(L),S(L);\mathbb Z)
\longrightarrow\mathbb Z\xrightarrow{\ 2\ }\mathbb Z
\longrightarrow H^2(D(L),S(L);\mathbb Z)\longrightarrow0.
$$
所以相对一次群为零，二次群为 $\mathbb Z/2$。用 $p^*\mathfrak o_L$ 作系数时，定理 12.4 给出 $H^1(D(L),S(L);p^*\mathfrak o_L)\cong H^0(S^1;\mathbb Z)=\mathbb Z$，$1$ 对应 $U_L^{\mathrm{tw}}$。其纤维上的恒等映射模二后是唯一非零的纤维类，因此约化恰给模二 Thom 类。普通整数的相对一次群为零，无法给出这份模二类的普通整数提升。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 给赤道角度 $\theta\in[0,2\pi]$，从 $1$ 出发的唯一覆盖提升是
$$
s_{12}(k\theta)=\cos(k\theta/2)+e_1e_2\sin(k\theta/2).
$$
末点为 $(-1)^k$。若 $k$ 奇，则从 $1$ 或 $-1$ 出发都不能闭合，故没有作为赤道过渡的连续提升；任何 Spin 结构在两边可缩的半球上都能提升给定正标架，不能绕过赤道的闭合要求。若 $k$ 偶，这条闭路径可以用作粘合，确实得到结构。另一方面该丛的 Euler 数为 $k$（选定赤道转角与球面取向约定），$w_2$ 是其模二化，给同样的偶数判别。球面的一次模二群为零，有结构时同构类恰一个。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 两矩阵的提升可以取 $e_1e_2$ 与 $e_2e_3$，对应两个坐标平面的半周旋转。由 Clifford 关系，
$$
(e_1e_2)(e_2e_3)=-e_1e_3,\qquad
(e_2e_3)(e_1e_2)=+e_1e_3.
$$
任选这两个提升的整体符号都不改变反交换关系。设 $a,b\in H^1(T^2;\mathbb F_2)$ 是两个圆周因子的生成元。三条线的方向类依次为 $a,a+b,b$，故
$$
w_2=a(a+b)+ab+(a+b)b=ab\ne0,
$$
因为 $a^2=b^2=0$ 而 $ab$ 是积的最高次生成元。于是这个丛没有 Spin 结构；这一判断来自特征类，不仅是「原来的平坦过渡表示不能用可交换的提升写下」。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 设 $a=w_1(\lambda)$。平凡直线不改变总类，故 $w(T\mathbb{RP}^d)=(1+a)^{d+1}$。当 $d$ 为三或五，$d+1$ 偶，故 $w_1=0$。$d=3$ 时二次项系数为 $\binom42=6$，在模二下为零，因此有 Spin 结构。$d=5$ 时系数为 $\binom62=15$，模二为一，$a^2$ 在 $\mathbb{RP}^5$ 中非零，故没有 Spin 结构。$\mathbb{RP}^3$ 的 $H^1(-;\mathbb F_2)\cong\mathbb F_2$，所以固定它的定向标架丛时，有两个同构类。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 写 $a=w_1(\lambda)$，有 $w(A)=(1+a)^2=1+a^2$，故 $A$ 可定向但 $w_2(A)\ne0$，没有 Spin 结构。对 $E$，$w(E)=w(A)^2=(1+a^2)^2=1$，因为模二中交叉项消失而 $a^4=0$。因此 $E$ 可定向也有 Spin 结构；在选定定向后同构类由 $H^1(\mathbb{RP}^2;\mathbb F_2)=\mathbb F_2$ 作用，恰有两个。向 $A$ 加平凡丛只会乘上总类 $1$，不会再添一个 $a^2$ 来抵消，故任意这样的稳定化仍非 Spin。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 定向曲面的切丛为定向秩二丛，$w_2$ 是整数 Euler 类的模二像。其 Euler 类在曲面基本类上的评价是 $\chi(\Sigma_g)=2-2g$，为偶数；由于 $H^2(\Sigma_g;\mathbb Z)\cong\mathbb Z$ 由该评价识别，模二后 $w_2=0$。因此存在 Spin 结构。每种结构相对于另一种的差由 $H^1(\Sigma_g;\mathbb F_2)\cong\mathbb F_2^{2g}$ 给出，故恰有 $2^{2g}$ 种同构类。球面只有一个，环面有四个。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** $w_2(T\mathbb{CP}^2)=\overline h$，二次整数群为 $\mathbb Z h$。按定理 14.2，行列式可以且只能取 $kh$，其中 $k$ 为奇数。取一个已有结构，令其行列式为 $h$（由同一判据确实能取）。所有别的结构各由一份第一陈类为 $jh$ 的线丛扭转，行列式从 $h$ 变成 $(1+2j)h$。因此每个奇整数都出现，而且只对应一个 $j$，故恰有一种结构。这里差别即使不指定行列式的具体同构也能被读出，因为没有二次整数二挠元。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 对任意定向实丛，系数正合列给 $2\beta(w_2(E))=0$。如果 $H^3(B;\mathbb Z)$ 没有非零二挠元，就只能有 $W_3(E)=0$，所以 $\operatorname{Spin}^c$ 结构存在。在 $S^2\times S^1$，取 $S^2$ 上第一陈类为正生成元的复线丛，沿第一投影拉回后取底层实秩二丛 $A$。它的 $w_2$ 是该生成元拉回的模二化，通过限制回 $S^2$ 可见非零，所以无 Spin 结构。这个非零类已经有整提升（正是原来的第一陈类），所以有 $\operatorname{Spin}^c$ 结构。这也与 $H^3(S^2\times S^1;\mathbb Z)\cong\mathbb Z$ 一致。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 限制到第一因子时 $b$ 为零，$w_2$ 变为 $a^2$；限制到第二因子时 $a$ 为零，变为 $b^2$。单个 $\mathbb{RP}^2$ 上，整数二次上同调由顶胞腔上的系数模掉二倍得到 $\mathbb Z/2$，其非零类模二即是方向类的平方。因此两份限制都通过了判据。

但在积空间上，两个三次胞腔的整数边界为中间二次胞腔的 $\pm2$ 倍，二次整上闭链在这个中间胞腔必须取零。两份外侧胞腔的整数提升可以同时实现两边限制，只能得到 $a^2+b^2$，不能添加在两边都限制为零的 $ab$。而 $w_2(E)$ 还必须包含 $ab$，故全局没有整数提升。分别在两因子上看不见这个交叉条件。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $\mathbb{RP}^3$ 的整数胞腔链中，二次到一次的微分是乘二，三次到二次的微分为零。因此二次上链全是上闭链，模掉一次余边界的 $2\mathbb Z$ 后得到 $H^2(\mathbb{RP}^3;\mathbb Z)\cong\mathbb Z/2$。平凡定向秩三丛有平凡的联合提升，它的行列式为平凡线丛。命题 14.4 给两种结构，另一种由非平凡的二挠线丛 $A$ 扭转。因为 $2c_1(A)=0$，$A^{\otimes2}$ 平凡，故两者的行列式都平凡。这没有使两种结构等同：相对于固定标架丛，扭转作用是自由的。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 定向使 $w_1(E)=w_1(F)=0$，所以 Whitney 乘法在二次给 $w_2(E\oplus F)=w_2(E)+w_2(F)$。连接同态 $\beta$ 可加，故 $W_3$ 同样可加。若分别存在带行列式 $L_E,L_F$ 的结构，则
$$
\rho_2 c_1(L_E\otimes L_F)=\rho_2 c_1(L_E)+\rho_2 c_1(L_F)
=w_2(E\oplus F).
$$
于是定理 14.2 给所要求的直和提升。另取例 14.6 中的同一个有向丛 $E$ 两遍。它们各自非 $\operatorname{Spin}^c$；但 $w_2(E\oplus E)=2w_2(E)=0$（系数为模二），故第十三章判据给直和一个 Spin 结构。这不要求两个直和项能各自提升。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 线丛连接矩阵是标量一形式，$A\wedge A=0$，所以其曲率是 $dA$。记 $a=i x\,dy,\ b=i z\,dw$，则 $a\wedge da=b\wedge db=0$，给 $T_{01}=T_{02}=0$。从 $a$ 到 $b$ 的直线路径的曲率平均是 $(da+db)/2$，故
$$
T_{12}=\kappa(b-a)\wedge(da+db)
=\kappa\bigl(x\,dy\wedge dz\wedge dw-z\,dx\wedge dy\wedge dw\bigr).
$$
另一方面 $\kappa a\wedge b=-\kappa xz\,dy\wedge dw$，对它求外微分，在含 $dz\wedge dy$ 的项交换一次次序，就得到同一个三形式。这说明边路径比较的差可在形式层面非零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 此时 $b=2a$，所以三角形的二形式是 $2\kappa\operatorname{tr}(a\wedge a)$。交换两个一次矩阵形式后取迹会变号，因此 $\operatorname{tr}(a\wedge a)=-\operatorname{tr}(a\wedge a)=0$，便有 $T_{01}+T_{12}=T_{02}$ 的实际形式等式。注意无迹并不等于矩阵形式本身为零：若 $a=U\,dx+V\,dy$，则 $a\wedge a=(UV-VU)\,dx\wedge dy$，当两个矩阵不交换时这个二形式可以非零。消失的是交换子的迹，不是交换子。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 由于 $d\alpha=dx_1\wedge dx_2+dx_3\wedge dx_4$，有 $(d\alpha)^2=2\,dx_1\wedge dx_2\wedge dx_3\wedge dx_4$。曲率是 $i\,d\alpha$，所以 $C=-2\kappa\,d\mathrm{vol}$，球体积为 $\pi^2/2$，体内积分是 $-\kappa\pi^2=-1/8$。边界直线路径为 $t\,i\alpha|_{\partial X}$，取迹传递得到 $T=-\kappa(\alpha\wedge d\alpha)|_{\partial X}$；Stokes 公式给
$$
\int_{\partial X}T=-\kappa\int_X d(\alpha\wedge d\alpha)
=-\kappa\int_X(d\alpha)^2=-1/8 .
$$
所以两项相减等于零。尽管这里全局丛平凡，体积分也并非自己等于零；恰好由边界修正抵消。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 记 $S=T(\nabla_\partial^0,\nabla_\partial^1)$。将三角形公式用于两条参考和同一条限制联络，得到 $v_1-v_0=-S+dV$，所以新旧相对类之差由 $(0,-S)$ 代表，因为 $(0,dV)=D(0,-V)$。两参考平坦的确给 $dS=0$，但一个闭三形式并非必然恰当。准确地说，$(0,-S)$ 是相对恰当对当且仅当 $[S]$ 落在 $i^*:H^3_{\rm dR}(X)\to H^3_{\rm dR}(\partial X)$ 的像里：由 $D(U,W)=(0,-S)$ 得 $dU=0$, $i^*U-dW=-S$，反之也可从这个上同调关系选出 $U,W$。单凭平坦性无法推出这一条件。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 记 $a=\nabla_1-\nabla_0$，并在整条仿射直线上令 $F_r$ 为 $\nabla_0+r a$ 的曲率。路径的被积项是 $\chi'(t)H(\chi(t))$，其中 $H(r)=2\kappa\operatorname{tr}(a\wedge F_r)$ 是关于 $r$ 的多项式三形式。取原函数 $K(r)=\int_0^r H(u)\,du$，直接由链式法则
$$
\int_0^1 \chi'(t)H(\chi(t))\,dt=K(\chi(1))-K(\chi(0))=\int_0^1 H(r)\,dr .
$$
这就是沿直线的传递，等式甚至在三形式层面成立。回头和绕过区间端点只是在同一条线上沿正反方向积分，反向份额被原函数自动抵消。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $da=-a^2$，故 $F_{A_h}=h\,da+h^2 a^2=(h^2-h)a^2$。由 (16.1)，$\operatorname{CS}(h a)=\kappa(-h^2+\tfrac23h^3)\operatorname{tr}(a^3)$。引理 16.2 给 $\int\operatorname{tr}(a^3)=-24\pi^2$，因此
$$
\int_{SU(2)}\operatorname{CS}(h a)=3h^2-2h^3.
$$
在 $h=0,1/2,1$ 时分别为 $0,1/2,1$；中间那条联络的曲率为 $-a^2/4$，并非平坦。定理 16.3 只说标架变换改变整数，不说每条联络本身有整数积分；这个连续多项式显示两者不可混淆。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 逆元在单位四元数坐标中是 $(t,x_1,x_2,x_3)\mapsto(t,-x_1,-x_2,-x_3)$。它由行列式 $-1$ 的线性等距变换限制到单位三球面，保外法向的径向规则，因而反转球面边界取向，度为 $-1$。左乘固定单位四元数也是线性等距变换；单位四元数群连通，故可以把左乘沿群中一条路连续变到恒等映射，度为 $1$。从 $A=0$ 起，原积分是零，分别作这两个映射给定的变换后，定理 16.3 给积分 $-1$ 与 $1$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 写 $g=\operatorname{diag}(z,\bar z)$，设 $\eta=z^{-1}dz$。它是在 $M$ 上全局有定义的虚值一形式；不需要把 $z$ 写成某个全局实函数的指数。由于 $z\bar z=1$，有 $\bar z^{-1}d\bar z=-\eta$，故
$$
g^{-1}dg=\operatorname{diag}(1,-1)\eta .
$$
三个矩阵因子都是同一个常矩阵，形式分量是 $\eta\wedge\eta\wedge\eta=0$，所以三次迹项为零。局部实角度及其整数跳变没有影响，因为只使用了全局定义的 $z^{-1}dz$。闭三流形上这类变换甚至不改变积分的实数值。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 根据连接算子的表示，$(A^g)^h$ 对应 $h^{-1}\bigl(g^{-1}(d+A)g\bigr)h=(gh)^{-1}(d+A)(gh)$，所以 $(A^g)^h=A^{gh}$，而不是 $A^{hg}$。先计算从 $A$ 到 $A^g$ 的积分差 $\deg(g)$，再从 $A^g$ 到 $(A^g)^h$ 的差 $\deg(h)$，相加后由一次变换的公式得到 $\deg(gh)=\deg(g)+\deg(h)$。取 $h=g^{-1}$，点乘为恒等元的常映射，度为零，因此 $\deg(g^{-1})=-\deg(g)$。若底空间有多个连通分量，照样逐分量计算并相加。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 设 $a=g^{-1}dg$，$d_M a=-a^2$，在柱子上
$$
\widehat F=dt\wedge a+(t^2-t)a^2,\qquad
\operatorname{tr}(\widehat F^2)=2(t^2-t)\,dt\wedge\operatorname{tr}(a^3).
$$
因为 $M$ 是三维，纯 $M$ 方向的四次项为零；含两份 $dt$ 的项也为零。其余两项中 $dt$ 越过二形式不变号，取迹后的两个贡献相等。积分 $2\int_0^1(t^2-t)\,dt=-1/3$，所以结果是 $-\kappa\int_M\operatorname{tr}(a^3)/3=\int_M g^*\Omega=\deg(g)$。虽然在两端截面限制后曲率为零，柱子内部仍有切向和参数方向的曲率，混合外积不必为零。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 一维纤维只有其自身一条线，所以 $P(E)=B$、$S=E$、$\xi=-c_1(E)$。推出是恒等，故 $s_k=(-c_1(E))^k$，和 $(1+c_1z)^{-1}$ 的系数一致。秩二时令 $s_E(z)(1+az+bz^2)=1$，依次得到 $s_1=-a$、$s_2=a^2-b$、$s_3=-a^3+2ab$。再用 $s_4=-as_3-bs_2$，得
$$
s_4=a^4-3a^2b+b^2.
$$
这些都是原底空间上同调环中的等式；如果底空间维数不足，一部分高次类会自然变成零。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** $c(E)=(1+h)(1-h)=1-h^2$，所以 $s_1=0,\ s_2=h^2$。由于 $r=2$，$p_!\xi^3=s_2=h^2$，积分为一。展开第二式时，$p_!(\xi^2 p^*h)=hs_1=0$，$p_!(\xi p^*h^2)=h^2$，纯底面项因 $p_!1=0$ 也没有贡献。因此推出后得到 $h^2+3h^2=4h^2$，积分为四。若 $E$ 平凡，则 $c(E)=1$，$s_2=0$，第一项变零；较高纤维幂的推出虽不由单根纤维度数直接看到，却会检测到丛的扭转。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 对每条线作张量得到 $S'=S\otimes p^*L$，故 $\xi'=\xi-p^*\ell$。用最高纤维幂规则，推出 $(\xi-p^*\ell)^r$ 只留下 $\xi^r$ 和 $-r p^*\ell\,\xi^{r-1}$，故
$$
s_1(E\otimes L)=s_1(E)-r\ell .
$$
再展开 $(\xi-p^*\ell)^{r+1}$，只有三个最高的纤维幂可贡献，得到
$$
s_2(E\otimes L)=s_2(E)-(r+1)\ell s_1(E)+\binom{r+1}{2}\ell^2.
$$
负号来自取的是张量后重言线的对偶，而不是把底面线丛的陈类直接加给 $\xi$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 因 $a^2=b^2=0$，倒数级数为
$$
(1+az)^{-1}(1-2bz)^{-1}=(1-az)(1+2bz)
=1+(-a+2b)z-2ab z^2.
$$
所以 $s_1=-a+2b,s_2=-2ab$，且 $p_!\xi^3=s_2$。由 $\int a b=1$，全空间积分为 $-2$。这个推出是整数陈类配对，不是对一个处处非负函数作体积积分；$\xi$ 在纤维上是正生成元，只规定 $p_!\xi=1$，不能强制全空间的更高幂也给非负数。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 设 $q:P(Q)\to P(E)$。因 $Q$ 秩二，$q_!\xi_2=1$，故前两项先沿 $q$ 推出成 $\xi_1^2,\xi_1^3$，再沿 $p$ 得 $1,-c_1(E)$。第三项用 $q_!\xi_2^2=-c_1(Q)$；由 $S$ 的第一陈类为 $-\xi_1$，有 $c_1(Q)=p^*c_1(E)+\xi_1$。沿 $q$ 推出后为 $-p^*c_1(E)\xi_1^2-\xi_1^3$；沿 $p$ 推出得到 $-c_1(E)+c_1(E)=0$。最后这个相消亦检查了两级塔上两次对偶取号必须一致。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 秩二时（18.3）给 $c_1=2\xi+(\chi_B+d)a$ 与 $c_2=\xi^2+(2\chi_B+d)a\xi$。用射影关系 $\xi^2=-d a\xi$，得 $c_2=2\chi_B a\xi$。又因 $a^2=0$，
$$
c_1^2=4\xi^2+4(\chi_B+d)a\xi=4\chi_B a\xi.
$$
所以积分依次是 $4\chi_B,2\chi_B$，与（18.4）中分别选 $(1,1)$ 和 $(2)$ 的结果相同。$d$ 并没有从 $c_1$ 的表达式里消失，它只在这些最高次配对里相消。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 这里 $\chi_B=2$、$d=1+3-2=2$，关系是 $\xi^3=-2a\xi^2$。由（18.3），
$$
c_1=3\xi+4a,\quad c_2=3\xi^2+10a\xi,\quad c_3=\xi^3+8a\xi^2=6a\xi^2 .
$$
展开前两种积，得 $c_1^3=27\xi^3+108a\xi^2$、$c_1c_2=9\xi^3+42a\xi^2$。分别代入关系，且 $\int a\xi^2=1$，得到所求三个数 $54,24,6$。改变直和线丛的三个次数会改变 $d$ 和关系，但同秩同底面的这三个数不会随之改变。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 亏格一使 $\chi_B=0$，由（18.4）各陈数都为零。另一方面，取一根纤维，所有底面类在其中限制为零，故由（18.3）有 $c_1(TP(E))|_{\mathbb{CP}^{r-1}}=r\xi|_{\mathbb{CP}^{r-1}}$。当 $r\ge2$，后者在 $H^2(\mathbb{CP}^{r-1};\mathbb Z)\cong\mathbb Z$ 中非零，所以原来的 $c_1$ 也非零。陈类是全空间各次数的上同调类，陈数只是在最高次乘积上求一个配对；很多陈类存在，并不保证其中任何顶次组合有非零积分。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** $a^2=0,\ \xi^2=-d a\xi$，而 $\int a\xi=1$，故 $\int u^2=-d m^2+2mn$。它对所有整数 $m,n$ 为偶恰当 $d$ 偶；若 $d$ 奇，只取 $(m,n)=(1,0)$ 已得到奇自交。交矩阵 $\bigl(\begin{smallmatrix}-d&1\\1&0\end{smallmatrix}\bigr)$ 的行列式恒为 $-1$，故实化后恰有一个正、一个负特征值，签名为零。这样签名不能区分 $d$ 的奇偶，整数自交的奇偶却可以。它们分别读出的是实二次型的符号分布和整数格上的整除性质。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 张量使每条陈根加上 $\ell a$，故 $d'=d+r\ell$；重言线张量后取对偶，给 $\xi'=\xi-\ell a$。在（18.3）的第一项中，$a^2=0$ 使替换只额外产生 $-j\ell\binom rj a\xi^{j-1}$。第二项本身已有 $a$，再替换它的 $\xi$ 不改结果；仅 $d$ 的替换产生 $r\ell\binom{r-1}{j-1} a\xi^{j-1}$。因 $j\binom rj=r\binom{r-1}{j-1}$，二者精确抵消。故每个 $c_j$ 都是原来的类，这也与射影化自然同一后的切丛不变相合，而非只在最高次积分中巧合。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 题解。** 由线丛的 Thom 公式，$\mathrm{Sq}(U_L)=(1+x)U_L$。而 $\mathrm{Sq}(x)=x+x^2$，故
$$
\mathrm{Sq}(xU_L)=(x+x^2)(1+x)U_L=(x+x^3)U_L.
$$
输入次数是二，中间应该升一次的两个 $x^2U_L$ 相消，所以 $\mathrm{Sq}^1(xU_L)=0$；升两次得到 $x^3U_L$。底空间中 $x^3\ne0$（只在 $x^5$ 开始截断），由 Thom 同构该相对类非零。也可用最高平方核算 $(xU_L)^2=x^2U_L^2=x^3U_L$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 题解。** 直和的总类是 $(1+a)(1+b)$，故 $w_1=a+b$、$w_2=ab$、更高次为零。Cartan 给
$$
\mathrm{Sq}(ab)=(a+a^2)(b+b^2)
=ab+(a^2b+ab^2)+a^2b^2.
$$
所以两个正次结果依次为 $a^2b+ab^2$、$a^2b^2$。式 (19.4) 在 $j=2$ 给 $\mathrm{Sq}^1w_2=w_1w_2$ 和 $\mathrm{Sq}^2w_2=w_2^2$，因 $w_3,w_4=0$；代入同样得到这两个结果。它们没有被截断，也没有把 $a^2b$ 误作 $ab^2$：两者在乘积的 Künneth 分解中位于不同双次数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 题解。** 设 $\mathbb R^5=\mathbb R^3\oplus\mathbb R^2$，把前一项中的直线 $\ell$ 视为点。射影空间的局部图以 $\ell$ 到选定补空间的线性映射作坐标；其中到后一项 $\mathbb R^2$ 的分量是法向坐标。因此 $\nu_i=\operatorname{Hom}(L,\underline{\mathbb R}^2)\cong L^*\oplus L^*$。记 $x$ 为环境的一次生成元、$t=i^*x$。法丛总类是 $(1+t)^2=1+t^2$。由于 $\int_{\mathbb{RP}^4}(i_!1)x^2=\int_{\mathbb{RP}^2}t^2=1$，可知 $i_!1=x^2$。由最高平方，$\mathrm{Sq}^2(x^2)=x^4$。另一方面，(19.2) 给 $\mathrm{Sq}^2(i_!1)=i_!t^2$，而这个顶次类求值为一，所以也等于 $x^4$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 题解。** 式 (19.4) 在 $j=3$ 化为 $\mathrm{Sq}^1w_3=w_1w_3$、$\mathrm{Sq}^2w_3=w_2w_3$，因为秩三使 $w_4,w_5$ 两项为零。最高平方则为 $\mathrm{Sq}^3w_3=w_3^2$。定向时 $w_1=0$，第一项必零，后两项不必零。例如在 $\mathbb{RP}^6\times\mathbb{RP}^6$ 上用方向类为 $a,b,a+b$ 的三条线丛，$w_1=0$，$w_2=a^2+ab+b^2$、$w_3=ab(a+b)$。于是 $w_2w_3=a^4b+ab^4$、$w_3^2=a^4b^2+a^2b^4$，都由两个不同的非零幂单项构成，故非零。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 题解。** 基 $1,h,h^2$ 的 Poincaré 对偶基顺次为 $h^2,h,1$。式 (19.3) 给出
$$
\Delta_!1=1\boxtimes h^2+h\boxtimes h+h^2\boxtimes1:
$$
逐个与互补双次数的基张量配对即可核对，非零正是乘到 $h^2$ 的三种情形。$\mathrm{Sq}^2 h=h^2$、$\mathrm{Sq}^2 h^2=0$、奇次平方为零，所以 Cartan 得
$$
\mathrm{Sq}^2(\Delta_!1)=h^2\boxtimes h+h\boxtimes h^2,\qquad
\mathrm{Sq}^4(\Delta_!1)=h^2\boxtimes h^2.
$$
由 (19.3) 与非退化配对，$\Delta_!a=(a\boxtimes1)\Delta_!1$：两者与任意 $b$ 配对都得到 $\int_X a\,\Delta^*b$。对 $a=h,h^2$ 分别乘入，恰得到上式两项；这也与 $\nu_\Delta=TX$ 及 $w_2(TX)=h,w_4(TX)=h^2$ 相容。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 题解。** 用 $x^{4-i}$ 作 (20.1) 的试验类，$\mathrm{Sq}^i(x^{4-i})=\binom{4-i}{i}x^4$，故 $v_0=1,v_1=x,v_2=x^2$，其余都由不稳定性为零。于是
$$
\mathrm{Sq}(1+x+x^2)=1+(x+x^2)+(x^2+x^4)=1+x+x^4.
$$
第十一章的稳定切丛结论给 $w=(1+x)^5$；将其在模二下展开并用 $x^5=0$，也得到 $1+x+x^4$。注意 $v_2=x^2$ 非零却不意味着 $w_2$ 非零，后者还收到 $\mathrm{Sq}^1(v_1)$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 题解。** 若 $M$ 有多个分支可逐个做。维数三说明对 $i\ge2$ 有 $i>3-i$，所以平方在 (20.1) 相应输入上恒为零，$v_i=0$。定向说明 $w_1(TM)=0$，而 (20.5) 给 $v_1=w_1(TM)$，于是 $v=1$。总平方 $\mathrm{Sq}(1)$ 只有零次项，故 $w(TM)=1$。例中没有通过可定向性直接推出 $w_2=0$；维数截断是不可少的一步。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 题解。** 流形实维六，$H^*(\mathbb{CP}^3)=\mathbb F_2[h]/(h^4)$，$h$ 为二次类。奇数次上同调为零，半维以上的 $v_i$ 也都消失，只需检查 $v_2$。它由四次类 $h^2$ 的平方运算决定，而
$$
\mathrm{Sq}^2(h^2)=\mathrm{Sq}^2(h)\,h+h\,\mathrm{Sq}^2(h)
=h^3+h^3=0 ,
$$
中间的 $\mathrm{Sq}^1(h)$ 项因奇次群为零。故 $v=1$，$w=\mathrm{Sq}(1)=1$。虽然 $\mathrm{Sq}^2(h)=h^2\ne0$，这个输入只有二次，不是用于记录六维流形 $v_2$ 的四次输入。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 题解。** 对分解型测试类 $x\boxtimes y$，Cartan 给
$$
\int_{M\times N}\mathrm{Sq}(x\boxtimes y)
=\left(\int_M\mathrm{Sq}(x)\right)\left(\int_N\mathrm{Sq}(y)\right)
=\int_{M\times N}(v(M)\boxtimes v(N))(x\boxtimes y).
$$
测试类张成，且 Poincaré 配对非退化，故所证乘积式成立。对两个 $\mathbb{RP}^2$，式 (20.2) 各给 $v=1+x$；把两个方向类记为 $a,b$，则总 Wu 类是 $(1+a)(1+b)$。再次取总平方得 $(1+a+a^2)(1+b+b^2)$，故 $w_2=a^2+ab+b^2$，$w_4=a^2b^2$。最高次项正是模二欧拉数的生成元。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 题解。** 因 $f_*$ 在顶次模二同调上是同构，两基本类均为唯一非零元，故 $f_*[M]_2=[N]_2$。任意 $a\in H^{n-i}(M)$ 写成 $f^*b$ 后，
$$
\int_M f^*v_i(N)\,a
=\int_N v_i(N)b=\int_N\mathrm{Sq}^i(b)=\int_M\mathrm{Sq}^i(a).
$$
最后一个等号用平方自然性。非退化配对给 $f^*v_i(N)=v_i(M)$。再用 Wu 公式和自然性得 $f^*w(TN)=w(TM)$。对任意总次数为 $n$ 的 Stiefel–Whitney 类乘积，拉回既保乘法又保顶次求值，所以特征数相同。这个论证只用同伦等价在上同调与同调上的作用；没有把连续映射的微分当作切丛同构。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1。** 反转定向，$h^2$ 在基本类上的取值从一变成负一，所以交形式仅有一条负方向，$\sigma=-1$。原来的实切丛没有变，$p_1$ 仍是 $3h^2$；改变的是基本类，第一 Pontryagin 数因此为 $-3$，式（21.1）同样给出 $-1$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2。** 设 $a,b$ 为两曲线的切丛第一陈类的拉回，则 $c_1=a+b,\ c_2=ab$。各因子实维二，故 $a^2=b^2=0$。$\int_X ab=(2-2g)(2-2h)$，所以
$$
c_1^2[X]=2(2-2g)(2-2h),\qquad
c_2[X]=(2-2g)(2-2h),\qquad \sigma(X)=0 .
$$
即使两个陈数都不为零，式（21.3）中的组合仍可抵消。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3。** 对二次曲面 $c_1=2h,\ c_2=2h^2$，$\int h^2=2$，得两个陈数分别为 $8,4$，故 $\sigma=0$。对三次曲面 $c_1=h,\ c_2=3h^2$，$\int h^2=3$，得两个陈数分别为 $3,9$，因而第一 Pontryagin 数为 $3-18=-15$、符号差 $-5$。第一 Pontryagin 数是定向取值，并且按（21.2）是两个量之差，不是曲率的非负范数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4。** 当 $d$ 偶，$c_1=(4-d)h$ 为偶倍，故 $w_2=0$。当 $d$ 奇，若 $h$ 模二为零，则 $h^2$ 模二也为零，其模二取值应为零，但 $\int h^2=d$ 是奇数。这说明此时 $h$ 模二非零，且 $4-d$ 奇，故 $w_2\ne0$。光滑复曲面已取向，由第十三章的提升障碍，$X_d$ 自旋恰在 $d$ 偶时。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5。** 交形式是 $r$ 个 $[1]$ 与 $s$ 个 $[-1]$ 的正交和，所以 $\sigma=r-s$、第一 Pontryagin 数 $3(r-s)$。当 $r=s=1$，两侧都会贡献 Euler 数三，作连通和时各切去示性数一的四球，沿示性数零的三球面黏合，得到 $\chi=4$。切丛平凡会使顶欧拉类和 Euler 数都为零，因此这个例子中的切丛并不平凡。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1。** 从两张图写的是同一个 $(x,y)$ 得 $s=1/v,\ t=uv$，其中 $v\ne0$。在两套射影坐标，万有线丛的标架分别为 $(1,v)$ 和 $(s,1)$；因 $(1,v)=v(s,1)$，纤维向量 $u(1,v)$ 等于 $t(s,1)$，故正常坐标正是线丛纤维坐标。第一张图上 $du\wedge d(uv)=u\,du\wedge dv$，第二张图上 $d(st)\wedge dt=t\,ds\wedge dt$。因为 $E$ 的局部方程分别是 $u=0$ 和 $t=0$，系数恰消失一阶。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2。** 起初 $b_2^+=1,b_2^-=0,c_1^2=9,c_2=3$。每吹一次，新添一条负方向、第一陈类平方减一、顶陈数加一，所以
$$
(b_2^+,b_2^-)=(1,r),\qquad
c_1^2=9-r,\quad c_2=3+r,\quad \sigma=1-r .
$$
当 $r=9$，相应为 $(1,9),0,12,-8$。这时虽然第一陈类平方的取值是零，它仍在每条例外曲线上取值一，故第一陈类本身非零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3。** 光滑四次曲面的原 $c_1=0$、$c_2[X]=24$、$\sigma=-16$。吹起后新 $c_1=-e$，其平方为 $-1$，新顶陈数为 $25$，符号差 $-17$；按（21.3）也有 $(-1-2\cdot25)/3=-17$。原曲面的 $w_2=0$，但新的 $c_1$ 在例外曲线上取值一，所以吹起引入了非零自旋障碍。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4。** 在总拉回基底，$e_1^2=e_2^2=-1,\ e_1\cdot e_2=0$。旧严格变换的对偶类为 $e_1-e_2$，新曲线类为 $e_2$，所以实际交数矩阵是
$$
\begin{pmatrix}-2&1\\1&-1\end{pmatrix}.
$$
新 $c_1$ 为来自原曲面的拉回减 $e_1$ 减 $e_2$。原类与两条曲线都正交，剩余项配对给 $(-e_1-e_2)\cdot(e_1-e_2)=0$ 和 $(-e_1-e_2)\cdot e_2=1$。因此旧实际曲线上第一陈类的取值也随着再次吹起改变了。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5。** 仍以 $h$ 表原超平面类的拉回，$L'$ 的对偶为 $h-e$。有 $h^2=1,h\cdot e=0,e^2=-1$（均记基本类取值），所以 $L'^2=(h-e)^2=0$，$(h-e)\cdot e=1$。新第一陈类为 $3h-e$，它在曲线上的取值为 $(3h-e)\cdot(h-e)=3-1=2$。

</div>

## 第二十三章　多条方程相交以后，切丛与陈数怎样改变

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

$n=1,N=3,D=6$，一次系数 $A=4-2-3=-1$。所以 $c_1(TX)=-i^\ast h$，由（23.5）有 $\chi(X)=\int_Xc_1=-6$。若连通，$\chi=2-2g$ 给出 $g=4$。取切丛正常列的行列式及射影 Euler 列，有 $K_X\simeq i^\ast\mathcal O(2+3-4)=i^\ast\mathcal O(1)$。其次数为六，也核对了曲线的典范丛次数 $2g-2=6$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

$n=2,N=4,D=8,A=5-2-4=-1$，$B=5-4-16=-15$，因此
$$
c_1^2[X]=8,\qquad
\chi(X)=\frac{8(1+15)}2=64,\qquad
\sigma(X)=\frac{8(-15)}3=-40.
$$
$c_1(TX)=-i^\ast h$，故 $w_2(TX_{\mathbb R})=i^\ast h\bmod2$。这个表示并未自动等于零；若要据此证明自旋，必须证明超平面限制的模二类消失。相反，要断言不自旋必须证明它非零。这里 $\int_X(i^\ast h)^2=8$ 为偶数，平方数的奇偶不能决定 $i^\ast h\bmod2$ 是否为零。因此仅凭本章的数值公式不能推出自旋或不自旋；不能把整系数表达式上出现奇数系数就当作非零模二类的独立证明。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

$n=3,N=5,D=8,S_1=6,S_2=20,S_3=72$。所以 $A=0,B=-14,C=-66$。由（23.7），$C_2=7,C_3=-22$，因此
$$
\int_X c_2(TX)i^\ast h=7\cdot8=56,\qquad
\chi(X)=-22\cdot8=-176.
$$
典范丛由取行列式得 $i^\ast\mathcal O(2+4-6)\simeq\mathcal O_X$。这些式子没有使用复三维完全交的 Hodge 数或分类。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

置 $x,y$ 为两个超平面类，$x^2=y^2=0$，$\int_Yxy=1$。$c_1(TY)=2x+2y$、正常线丛的第一陈类为 $\lambda=ax+by$，因而 $c_1(TX)=i^\ast((2-a)x+(2-b)y)$。按（23.3）求积分，
$$
\chi(X)=[xy]((2-a)x+(2-b)y)(ax+by)
=2a+2b-2ab.
$$
连通曲线有 $2-2g=\chi(X)$，故 $g=(a-1)(b-1)$。取 $(a,b)=(2,3)$，得 $\chi=-2$、$g=2$。若直接把 $(a,b)$ 合成一个射影次数，就会丢失环境空间的两个独立生成元及其平方为零的关系。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

在环境环 $\mathbb Z[x,y]/(x^2,y^3)$ 中，$c(TY)=(1+x)^2(1+y)^3$ 的一次部分为 $2x+3y$、二次部分为 $6xy+3y^2$。除以 $1+x+3y$，一次部分变为 $x$，二次部分为
$$
(6xy+3y^2)-(2x+3y)(x+3y)+(x+3y)^2
=3xy+3y^2.
$$
故 $c_1^2[X]=0$。二次部分乘上 $\lambda=x+3y$ 后取 $xy^2$ 系数，是 $9+3=12$，即 $c_2[X]=12$。第一 Pontryagin 数为 $0-2\cdot12=-24$，符号差为负八。也可按正常丛相减先算 $p_1=3y^2-(x+3y)^2=-6xy-6y^2$，乘 $x+3y$ 得顶系数负二十四。

</div>

## 第二十四章　双覆盖的分支曲线怎样改变特征数

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

横截截面 $s$ 的零点由第一陈类 $c_1(L^{\otimes2})=2c_1(L)$ 计数，因此简单零点有 $2d$ 个，每点按复方向贡献一。由（24.5）的第一式和次数二，
$$
\chi(X)=2\int_Y(c_1(TY)-l)=2(2-2g-d).
$$
若覆盖曲线连通，令其亏格为 $g_X$，则 $2-2g_X=4-4g-2d$，所以 $g_X=2g+d-1$。相比不分支双覆盖的亏格 $2g-1$，简单分支共添 $d$，即分支点数的一半。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

$L=\mathcal O(4)$，$K_Y=\mathcal O(-3)$，故 $K_X\simeq\pi^\ast\mathcal O(1)$。$c_1(TX)=-\pi^\ast h$，其平方数为二。由（24.8），
$$
\chi(X)=6-24+64=46,\qquad
\sigma(X)=2-32=-30.
$$
分支次数为八，故 $\chi(B)=8(3-8)=-40$。Euler 修正给 $2\chi(Y)-\chi(B)=2\cdot3+40=46$；签名修正给 $2\sigma(Y)-2\int_Yl^2=2-2\cdot16=-30$。两种修正吻合正合列所算的数值。此外 $c_1^2[X]-2\chi(X)=2-92=-90$，除以三仍是负三十，核对 Pontryagin 数。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

分歧除子 $R$ 是 $\pi^\ast L$ 上横截截面的零集，故其 Poincaré 对偶为 $\pi^\ast l$；分支除子 $B$ 的对偶为 $2l$。用次数二，
$$
R^2=\int_X(\pi^\ast l)^2=2\int_Y l^2,\qquad
B^2=\int_Y(2l)^2=4\int_Yl^2=2R^2.
$$
平面双覆盖 $d=3$ 时 $\int_Yl^2=9$，故 $R^2=18$、$B^2=36$。$B$ 是六次平面曲线，由切丛正常列 $\chi(B)=6(3-6)=-18$。因为 $R\cong B$，$\chi(R)=-18$，与 $R^2=18$ 的符号不同。这正说明一条曲线内部的 Euler 类与它在曲面中正常线丛的度数是不同对象。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

在环境环中 $l=x+3y$，$l^2=6xy$；$c_1-l=x-y$，$(c_1-l)^2=-2xy$。因此 $c_1^2[X]=-4$。由（24.9），$\chi(X)=8-4-12+24=16$，$\sigma(X)=-12$。独立计算分支曲线的 Euler 数，
$$
\chi(B)=\int_Y2l(c_1-2l)
=\int_Y(2x+6y)(-4y)=-8 .
$$
故 $2\chi(Y)-\chi(B)=8+8=16$，确认 Euler 公式。又 $\sigma(Y)=0$、$\int_Yl^2=6$，符号差修正为负十二；两者与 $(-4-32)/3=-12$ 一致。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

记 $h=c_1(\mathcal O(1))$。在环境的截断环中，
$$
(1+h)^4\frac{1+4h}{1+8h}
=(1+4h+6h^2+4h^3)(1-4h+32h^2-256h^3)
=1+22h^2-148h^3
$$
（只保留前三次项）。因此 $c_1(TX)=0,c_2(TX)=22\pi^\ast h^2,c_3(TX)=-148\pi^\ast h^3$。由次数二，$\int_X\pi^\ast h^3=2$，故
$$
\int_X c_2(TX)\pi^\ast h=44,\qquad
\chi(X)=\int_X c_3(TX)=-296.
$$
最后，由 $K_Y=\mathcal O(-4)$，$K_X\simeq\pi^\ast(K_Y\otimes\mathcal O(4))\simeq\mathcal O_X$。整个推导只用复三维的切丛及顶陈类，未使用实四维的符号差公式。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解 25.1。** 两个根都为 $x$，故 Todd 类为 $Q(x)^2$。直接展开至根次数三得
$$
1+x+\left(\frac14+\frac16\right)x^2+\frac1{12}x^3
=1+x+\frac5{12}x^2+\frac1{12}x^3.
$$
而 $c_1=2x$、$c_2=x^2$，代入 (25.5) 得一次 $x$、二次 $(4x^2+x^2)/12=5x^2/12$、三次 $(2x)(x^2)/24=x^3/12$，计算一致。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解 25.2。** 由 (25.5)，$c_1(E)=0$ 使 Todd 一次为零，二次为 $c_2(E)/12$，三次因包含因子 $c_1(E)$ 也为零。故截断 Todd 类为 $1+c_2(E)/12$。也可由形式根 $x,-x$ 相乘 $Q(x)Q(-x)$，该乘积为偶函数，其低次奇数项都消失。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解 25.3。** 曲线线丛公式给
$$
\chi(X,L)=\deg L+1-g=7+1-3=5.
$$
它表示 $\dim H^0(X,L)-\dim H^1(X,L)=5$，而非两者的单独数值。仅有差值不能确定两个非负整数。若再利用典范线丛次数或 Serre 消失、Serre 对偶等额外信息，可以进一步计算；这已经超出单用 Euler 特征的结论。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解 25.4。** 由 (25.10)，$\chi(\mathbb{CP}^3,\mathcal O(k))=(k+1)(k+2)(k+3)/6$。代入 $k=2,-2,-4$，依次得
$$
\frac{3\cdot4\cdot5}{6}=10,\qquad
\frac{(-1)\cdot0\cdot1}{6}=0,\qquad
\frac{(-3)(-2)(-1)}{6}=-1.
$$
负一没有矛盾，因为 Euler 特征是层上同调维数的交错和。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解 25.5。** 复三维结构层的 Chern 特征为一，积分只取 Todd 次数三（普通上同调次数六）。由 (25.5) 该项为 $c_1c_2/24$，故
$$
\chi(X,\mathcal O_X)=48/24=2.
$$
虽然 $c_3$ 本来也处于次数六，但在 Todd 多项式内部其贡献已抵消，因而这个特定的全纯 Euler 量并不使用独立的 $\int c_3$；后者仍有其它意义，例如复切丛的顶 Euler 数。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 由 (26.3)，
$$
\chi(\mathcal O(3,-2))=(3+1)(-2+1)=-4.
$$
这是 $h^0-h^1+h^2$ 的交错和，完全可能为负，并不表示存在负维数的截面空间。没有正扭转消失条件时不能把 Euler 特征直接认作 $h^0$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 曲面式 (26.9) 给 $2k^2+2$，在 $k=0,1,2$ 分别为 $2,4,10$。二项式公式为 $\binom{k+3}{3}-\binom{k-1}{3}$，广义二项式意义下依次为
$$
\binom33-\binom{-1}3=1-(-1)=2,\quad
\binom43-\binom03=4,\quad
\binom53-\binom13=10.
$$
所以两套计算一致。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 将 $N=3,d=2$ 代入 (26.5)，得
$$
\binom{k+3}{3}-\binom{k+1}{3}
=\frac{(k+3)(k+2)(k+1)-(k+1)k(k-1)}6
=(k+1)^2.
$$
双射影直线上的对角线丛 $\mathcal O(k,k)$ 根据 (26.3) 的 Euler 特征也为 $(k+1)^2$。这符合光滑二次曲面在 Segre 嵌入下的超平面丛为 $\mathcal O(1,1)$ 的标准几何识别。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 三个次数为二、二、三，子集和按基数分布为：空集零；单元素二、二、三；双元素四、五、五；全体七。于是 (26.5) 化成
$$
\begin{aligned}
\chi={}&\binom{k+5}{5}-2\binom{k+3}{5}-\binom{k+2}{5}
+\binom{k+1}{5}+2\binom{k}{5}-\binom{k-2}{5}.
\end{aligned}
$$
维数 $n=5-3=2$，完全交度数 $2\cdot2\cdot3=12$，故由 (26.7) 最高次系数为 $12/2!=6$。交错式虽然由五次多项式组成，但最终次数恰为二。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 在 (26.5) 取 $N=3$、唯一超曲面次数 $d$、$k=0$，得
$$
\chi(\mathcal O_X)=\binom33-\binom{3-d}{3}
=1+\frac{(d-1)(d-2)(d-3)}6.
$$
当 $d=1,2,3$ 时乘积中均含零因子，故为一；当 $d=4$ 时乘积为六，故为二。这与前三种低次数光滑曲面和四次曲面的结构层 Euler 特征计算相容；单凭该 Euler 数本身不需要断言具体曲面的额外几何类型。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 复线丛实化的形式 Pontryagin 根平方为 $x^2$，故
$$
\widehat A(L_{\mathbb R})=1-\frac{x^2}{24}+\frac{7x^4}{5760}+\cdots .
$$
为了核对 Todd 类低次关系，乘 $e^{x/2}=1+x/2+x^2/8+\cdots$，根次数一为 $x/2$，次数二为 $x^2(1/8-1/24)=x^2/12$，与 $Q(x)=x/(1-e^{-x})$ 的相应项相符。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 由 (27.6)，
$$
\chi(X,L)=-(-96)/24=4.
$$
四维符号定理给 $\sigma(X)=p_1[X]/3=-32$。亦可由 (27.7) 验证 $\sigma=-8\chi=-32$，确是十六的倍数。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** Serre 对偶给 $h^2(L)=h^0(L)=3$。因此
$$
\chi(X,L)=3-4+3=2,
\qquad \sigma(X)=-8\chi(X,L)=-16.
$$
题给 $h^1=4$ 本身为偶数，与定理 27.4 的中间交替完美配对要求一致。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 复三维对应实六维，而 $\widehat A$ 仅含普通上同调次数四的倍数的项，不存在次数六分量。根据 (27.5)，
$$
\chi(X,L)=\int_X\widehat A(T_{X,\mathbb R})=0.
$$
此结论仅为交错和为零，并不要求每个全纯上同调群均为零。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 六次曲面上 $h^2[X]=6$，由切丛总 Chern 类 $(1+h)^4/(1+6h)$ 得 $c_1=-2h$、$c_2=18h^2$，因此 $\chi(\mathcal O_X)=(4+18)6/12=11$。对 $L=\mathcal O_X(1)$，除数类 $D=h$、典范类 $K_X=2h$，由 (26.1) 得
$$
\chi(X,L)=11+\tfrac12 h(h-2h)[X]
=11-3=8.
$$
所以符号 $\sigma=-8\chi=-64$。用 $p_1[X]=(c_1^2-2c_2)[X]=(4-36)6=-192$ 核对，除以三也得负六十四。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 两根因子的低次展开为 $(1+y_1/3-y_1^2/45)(1+y_2/3-y_2^2/45)$。二次部分为
$$
-\frac{y_1^2+y_2^2}{45}+\frac{y_1y_2}{9}
=\frac{-(y_1+y_2)^2+7y_1y_2}{45}.
$$
由 $p_1=y_1+y_2,p_2=y_1y_2$，正是 $(7p_2-p_1^2)/45$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 由 (28.7)，$P=896\cdot2+4\cdot16=1856$、$Q=128\cdot2+7\cdot16=368$。核对
$$
7Q-P=7\cdot368-1856=720=45\cdot16,
$$
$$
7P-4Q=7\cdot1856-4\cdot368=11520=5760\cdot2.
$$
两式都符合给定符号及 A-hat 数。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 由乘积公式 (28.8)，$P=2\cdot3\cdot3=18$、$Q=9$。故
$$
\sigma=\frac{7\cdot9-18}{45}=1,\qquad
\widehat A=\frac{7\cdot18-4\cdot9}{5760}=\frac1{64}.
$$
$\mathbb{CP}^2$ 的第二 Stiefel–Whitney 类是其超平面类模二，非零；乘积上该类为两个因子的拉回之和，限制到一个因子仍非零。因此乘积不是自旋流形，不能应用自旋 Dirac 指标的整数结论，A-hat 数为分数并不矛盾。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** A-hat 特征数由 (27.2) 必为
$$
\frac{7P-4Q}{5760}=\frac{175-40}{5760}=\frac3{128},
$$
不是整数。如果该流形存在自旋结构，外部定理 28.3 会迫使此数为整数，所以它不能是自旋流形。符号公式同时给 $(70-25)/45=1$，定向流形的符号整性仍完全成立。无需辨认它是否具体为 $\mathbb{CP}^4$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 将 $A=0$ 代入 (28.7) 得 $P=4\sigma,Q=7\sigma$。若还知道 $\sigma=0$，则两个 Pontryagin 数均为零。但闭八维流形不能仅据这些特征数推定可缩；例如八维环面 $T^8$ 的切丛平凡，所以两个 Pontryagin 数均为零，却有基本群 $\mathbb Z^8$，不是可缩空间。因此这些数值只反映某些特征类积分，不足以恢复完整同伦型。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 直接展开
$$
(1+y e^{-x_1})(1+y e^{-x_2})
=1+y(e^{-x_1}+e^{-x_2})+y^2e^{-(x_1+x_2)}.
$$
零次系数是 $\Lambda^0E^*$ 的平凡线丛 Chern 特征一；一次系数为对偶丛的两个根的指数和；二次系数为行列式对偶线丛的指数，其第一 Chern 类为 $-x_1-x_2$。这与外幂阶数的定义一致。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 曲线结构层的 Euler 特征为 $1-g$。由 Serre 对偶或定理 29.4 在复维数一的情形，$\chi(C,\Omega_C^1)=g-1$。故
$$
\chi_y(C)=(1-g)+(g-1)y=(1-g)(1-y).
$$
在 $y=0$ 为 $1-g$；在 $y=-1$ 为 $2-2g$，恰为普通曲面的拓扑 Euler 数；在 $y=1$ 为零，符合复维数奇数的 L 类顶次项消失。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 奇复维数的对偶对称给 $\chi(\Omega_X^2)=-b$、$\chi(\Omega_X^3)=-a$，故
$$
\chi_y(X)=a+by-by^2-ay^3.
$$
在 $y=-1$ 代入得 $a-b-b+a=2(a-b)$，由 (29.5) 这就是顶 Chern 数 $\int_Xc_3(T_X)$。同时 $y=1$ 为零。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 射影直线亏格零，故 $\chi_y(\mathbb{CP}^1)=1-y$。由乘积定理，
$$
\chi_y(\mathbb{CP}^1\times\mathbb{CP}^1)=(1-y)^2=1-2y+y^2.
$$
在 $y=-1$ 得四，为两个二球面乘积的拓扑 Euler 数；在 $y=1$ 得零，即符号零；在 $y=0$ 得一，亦核对第二十六章的结构层 Euler 特征。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 每个根因子在 $y=1$ 为 $2L(x/2)$，其中此处 $L(x)=x/\tanh x$ 表示单根幂级数，所以 $d$ 个因子提出 $2^d$。积分选取根次数 $d$ 的齐次分量，齐次多项式在每个根缩为原来一半时整体乘 $2^{-d}$，恰使外部因子消失。故所得是 L 类的顶次积分。L 类只包含普通次数四的整数倍，若复维数 $d$ 奇数，实维数 $2d$ 不是四的倍数，所需顶次数项缺失，所以积分零。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 由 (30.1)，首尾系数为 $(9+3)/12=1$，中间系数为 $(9-5\cdot3)/6=-1$。因此
$$
\chi_y(\mathbb{CP}^2)=1-y+y^2,
$$
恰好与定理 30.4 取 $n=2$ 的结果一致。三个特化依次为 $\chi_0=1$、$\chi_{-1}=3$、$\chi_1=1$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 此时 $P=0,Q=24$，代入 (30.1) 得首尾系数二、中间系数负二十，故 $\chi_y=2-20y+2y^2$。四次曲面具有同一对 Chern 数，所以这个多项式相同。但 chi-y 属仅由切丛 Chern 数决定，不包括所选超平面线丛的自交信息。第二十六章算出 $(2,3)$ 完全交的超平面自交为六，而四次曲面为四，因此两者的对应扭转 Hilbert 多项式不同。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 由所给 Chern 类，
$$
R=c_1c_2[X]=2\cdot4\cdot3=24,\qquad S=c_3[X]=-2\cdot3=-6.
$$
故 (30.2) 中 $a=R/24=1$，$b=a-S/2=1+3=4$，于是
$$
\chi_y(X)=1+4y-4y^2-y^3.
$$
核对 $y=-1$ 得 $-6$，为顶 Chern 数；$y=0$ 得一，与第二十六章结构层 Euler 特征一致。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 每个 $\mathbb{CP}^2$ 的多项式为 $1-y+y^2$，故乘积为
$$
(1-y+y^2)^2=1-2y+3y^2-2y^3+y^4.
$$
代 $y=-1,0,1$ 依次得 $9,1,1$；它们分别为拓扑 Euler 数、结构层 Euler 特征和符号。第三个值也与两个射影平面的符号乘积吻合。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 由 $y=-1$ 特化，$Q=4+18+4=26$。常数项给 $(P+Q)/12=4$，所以 $P=48-26=22$。由 $y=1$ 特化，符号为 $4-18+4=-10$；用四维公式核对，
$$
(P-2Q)/3=(22-52)/3=-10.
$$
因此两 Chern 数分别为 $22,26$，符号为负十。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** $r=3,p=2$ 给 $a=\binom21=2$、$b=\binom10=1$，故秩三、$c_1(\Lambda^2 E)=2c_1$、$c_2(\Lambda^2E)=c_1^2+c_2$。三个根为 $x_1+x_2,x_1+x_3,x_2+x_3$，亦可写成 $c_1-x_i$（$i=1,2,3$）。其一次和为 $3c_1-c_1=2c_1$，二次基本对称和为
$$
3c_1^2-c_1(2c_1)+c_2=c_1^2+c_2,
$$
与公式吻合。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 由 (31.6)，$R=\binom42=6$、$a=\binom43=4$、$b=\binom44=1$。故 (31.8)、(31.9) 给
$$
\operatorname{rank}\operatorname{Sym}^2 E=6,\qquad
c_1(\operatorname{Sym}^2 E)=4c_1(E),\qquad
c_2(\operatorname{Sym}^2 E)=5c_1(E)^2+5c_2(E).
$$
其六个根为 $2x_i$ 的三个及 $x_i+x_j$ 的三个，权重数亦核对秩六。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 两个原根为 $x,-x$，三次对称幂根列表为 $3x,x,-x,-3x$。其和零，平方和为 $(9+1+1+9)x^2=20x^2$，所以
$$
c_1=0,\qquad c_2=-10x^2.
$$
用 (31.9) 核对：$r=2,m=3$ 给 $a=\binom42=6,b=\binom43=4$；原 $c_1=0,c_2=-x^2$，故 $c_2(\operatorname{Sym}^3E)=(6+4)(-x^2)$，同样为 $-10x^2$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 因原 $c_1(E)=0$，两种第一 Chern 类均为原 $c_1$ 的整数倍，所以一律为零，不需要再限制 $p,m$（在定义的外幂和对称幂范围内即可）。第二 Chern 类公式化为
$$
c_2(\Lambda^pE)=
\left(\binom{r-1}{p-1}-\binom{r-2}{p-2}\right)c_2(E)
=\binom{r-2}{p-1}c_2(E),
$$
$$
c_2(\operatorname{Sym}^mE)
=\left(\binom{m+r-1}{r}+\binom{m+r-1}{r+1}\right)c_2(E)
=\binom{m+r}{r+1}c_2(E).
$$
最后的化简分别用了 Pascal 恒等式及越界二项式为零的约定。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 秩二时 $a=m(m+1)/2$，$b=(m-1)m(m+1)/6$。代入 (31.9)，得到
$$
\begin{aligned}
a+b&=\frac{m(m+1)(m+2)}6,\\
\binom a2-b&=\frac{m(m-1)(m+1)(3m+2)}{24}.
\end{aligned}
$$
故 $c_2(\operatorname{Sym}^mE)$ 是前式第二个系数乘 $c_1^2$，第一个系数乘 $c_2$。当 $m=0$ 二者均零；当 $m=1$ 分别为零与一，恢复 $E$；当 $m=2$ 分别为二与四，核对 $2c_1^2+4c_2$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 把实际丛写成虚类之和，张量平方为
$$
[E]^2=[L_1]^2+2[L_1][L_2]+[L_2]^2.
$$
而 $\Lambda^2 E=L_1\otimes L_2$，故减去两份该线丛得到
$$
\psi^2(E)=[L_1]^2+[L_2]^2.
$$
这正与分裂空间上的 Adams 公式相同，且虚秩为二，而普通张量平方的秩为四。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** Adams 运算保持虚秩，所以秩为二。由 (32.6)，$c_1=3c_1(E)=0$，$c_2=9z$。原 $\operatorname{ch}_2(E)=(c_1^2-2c_2)/2=-z$，故 (32.5) 给 $\operatorname{ch}_2(\psi^3E)=-9z$。由新的 Chern 类再计算 $\operatorname{ch}_2$ 也恰为 $-9z$，两式一致。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 写 $u_j=\operatorname{ch}_j(u)$，则 $A=u_0+u_1+u_2$、$B=u_0+2u_1+4u_2$、$C=u_0+3u_1+9u_2$。由二阶差分，
$$
u_2=\tfrac12(C-2B+A).
$$
再用 $B-A=u_1+3u_2$ 得
$$
u_1=4B-\tfrac52 A-\tfrac32 C,\qquad
u_0=3A-3B+C.
$$
逐项回代即可核对三个系数。它们是有理上同调中的线性组合，不涉及整数 K 群分裂。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 曲线只有零、一次 Chern 特征次数。Todd 零次为一，Todd 一次积分为 $1-g$；Chern 特征零次为秩 $r$，一次积分为 $d$。因此 (32.7) 给
$$
\chi(C,\psi^mE)=r(1-g)+md.
$$
它和原丛的曲线 Riemann–Roch 关系相同，只是 Adams 运算保持秩并将第一 Chern 类乘 $m$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 代入 $m=3$ 得
$$
2+\tfrac92\cdot3+\tfrac32\cdot9
=2+\tfrac{27}{2}+\tfrac{27}{2}=29.
$$
由 Newton 多项式 $\psi^3(E)=E^{\otimes3}-3E\otimes\Lambda^2E+3\Lambda^3E$，若秩为二，则三项虚秩分别为八、六、零，虚秩 $8-6+0=2$。而普通 $E^{\otimes3}$ 的秩是八。故 Adams 虚丛的 RR 指数不是将原切丛简单取三次张量所得的指数。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 取 $r=s=2$，由 (33.1)–(33.2)
$$
c_1(E\otimes F)=2a+2b,\qquad
c_2(E\otimes F)=a^2+3ab+b^2+2u+2v.
$$
张量积秩四；二次中的交叉系数为 $rs-1=3$，它不是直接将两丛总 Chern 类相乘所得，因为张量根是两丛各根的两两和。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 设 $\ell=c_1(L)$。由 (33.3)，
$$
c_1(E\otimes L)=3\ell,\qquad c_2(E\otimes L)=w+3\ell^2.
$$
故
$$
\Delta(E\otimes L)=6(w+3\ell^2)-2(3\ell)^2=6w=\Delta(E).
$$
再由 (33.5)，$\operatorname{End}(E)$ 的第二 Chern 类也是 $6w$，且第一 Chern 类为零。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 因秩为二，$\operatorname{ch}_2=(c_1^2-2c_2)/2$，所以
$$
c_1^2-4\operatorname{ch}_2
=c_1^2-2(c_1^2-2c_2)=4c_2-c_1^2,
$$
正是 (33.4) 取 $r=2$ 的判别式。尽管 Chern 特征在有理上同调中计算，组合的右端为整数 Chern 类多项式。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 由 (33.8)，张量丛秩为六，其判别式数
$$
3^2\cdot8+2^2\cdot18=72+72=144.
$$
归一化量为 $144/6^2=4$。分别看两个原丛，归一化量为 $8/2^2=2$、$18/3^2=2$，相加也为四。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 原根为 $2h,-h$，故 $c_1=h,c_2=-2h^2$，于是
$$
\Delta[X]=(4(-2h^2)-h^2)[X]=-9.
$$
扭转 $\mathcal O(1)$ 后两根为 $3h,0$，所以 $c_1=3h,c_2=0$，判别式数为 $-9$。两次根差都为 $3h$，这直接体现线丛共同平移不变性。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 秩 $r=s=1$，且 $z_E=a^2/2,z_F=b^2/2$。代入 (34.2)，用 $c=-K_X$，
$$
\chi(E,F)=\chi(\mathcal O_X)+
\int_X\left(-\frac{(b-a)K_X}2+\frac{a^2+b^2-2ab}2\right)
=\chi(\mathcal O_X)+\frac{(b-a)(b-a-K_X)}2.
$$
这与对 $E^*\otimes F$ 这个第一 Chern 类为 $b-a$ 的线丛直接应用曲面 Riemann–Roch 一致。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 线丛的秩为一，第二 Chern 类为零，故第三坐标为 $t=1+a^2/2=4$，即 $v(L)=(1,a,4)$。自配对
$$
\langle v,v\rangle=a^2-2(1)(4)=6-8=-2.
$$
于是 $\chi(L,L)=-v^2=2$，也可由 $\operatorname{End}(L)=\mathcal O_X$ 的 Euler 特征二直接核对。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** $z_E[X]=-\!c_2[X]=-4$，故 $v(E)=(2,0,-2)$。自配对为 $0-2(2)(-2)=8$，所以 $\chi(E,E)=-8$。若额外斜率稳定，由 (34.11)
$$
\dim\operatorname{Ext}^1(E,E)=2+8=10.
$$
也可由 $\Delta=4c_2=16$ 和 (34.4) 核对 $\chi=2\cdot2^2-16=-8$。一阶维数的结论使用了稳定性，Euler 交错和本身不需要。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 由 (34.10)，新秩仍二，新二次类为 $a+2\ell$，第三坐标为
$$
3+a\ell+\frac{2}2\ell^2=3+1+2=6.
$$
原自配对为 $4-2\cdot2\cdot3=-8$。新二次类平方为 $4+4\cdot1+4\cdot2=16$，新自配对为 $16-2\cdot2\cdot6=-8$，确实不变。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 线丛秩一且 $\operatorname{End}(L)=\mathcal O_X$，所以 $\operatorname{Ext}^1(L,L)=H^1(X,\mathcal O_X)=0$，与定理 (34.11) 一致：秩一的判别式为零，$0-2+2=0$。更一般地，(34.11) 的逻辑前提是已经给定一个斜率稳定向量丛，然后计算其一阶自扩张空间。即使右边为非负整数，也没有由此构造稳定丛或验证其存在；这些属于独立的存在问题，不能把必要的数值条件当作充分条件。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 记 $u=c_1(E)$，因 $E$ 为线丛，$P(E)\cong X$ 且重言线正是 $E$。由倒数公式，
$$
c_f(F-E)=\sum_{j=0}^f c_j(F)(-u)^{f-j}.
$$
若 $F$ 的形式根为 $b_j$，右式为 $\prod_{j=1}^f(b_j-u)=c_f(F\otimes E^*)$。分裂原理保证恒等式回到原空间。原映射此时是 $F\otimes E^*$ 的截面，故符合通常横截零点类公式。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 记 $h=c_1(H)$。差丛总 Chern 多项式为
$$
\frac{(1+hz)^3}{1+hz}=(1+hz)^2.
$$
预期复余维 $3-2+1=2$，所以取 $c_2=h^2$，积分为一，且正则零点均取正号，故有一个点。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 两秩都为二，所以应用 (35.6) 的第一类：
$$
c_1(F-E)=(3+4-1-2)h=4h .
$$
在 $\mathbb{CP}^1$ 积分得四，故在题目假设下零点有四个。两个秩二丛同时张量次数 $\ell$ 的同一线丛，其各自第一类都加 $2\ell h$，差保持不变。几何上纤维映射 $\varphi_p\otimes\operatorname{id}_{L_p}$ 与原映射的秩相同，且这种扭转局部只须选取线丛标架即可识别，因此零点及横截性都保持。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 对偶化以后，映射为 $(H^*)^{\oplus2}\to\mathcal O^3$ 的降秩一问题。取 $h=c_1(H)$，有
$$
c(E^*-F^*;z)=(1-hz)^{-2}
=1+2hz+3h^2 z^2+\cdots.
$$
复余维 $3-2+1=2$，故点数为 $\int_{\mathbb{CP}^2}3h^2=3$。这里须使用对偶后的差丛，不能把原来的不满射映射直接代入要求 $e\le f$ 的 (35.6)。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 由命题 35.4，一般系数横截各秩层。秩不超过一的层具有复余维至少 $(3-1)(4-1)=6$，大于底空间复维二，因而不会出现。秩二的层余维 $(3-2)(4-2)=2$。差丛总 Chern 类为 $(1+hz)^4$，故其第二类为 $6h^2$。积分得六点。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 此时 $a=2$，$C_1=2h,C_2=h^2,C_3=0$，故 $C_2^2-C_1C_3=h^4$，积分为一。另一方面，秩零等价于四个元素全零。一般参数下四条独立线性方程在五维齐次坐标向量空间的公共核是一维，其射影化是唯一一点；独立性也使零点处的四个仿射方向横截。两种计算一致。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 有 $a=4-3+2=3$，$C_2=6h^2,C_3=4h^3,C_4=h^4$。所以
$$
C_3^2-C_2C_4=(16-6)h^6=10h^6.
$$
底空间上积分为十。更深的核为三维，即秩零，其固定秩层的复余维为 $3\cdot4=12>6$，由一般参数的横截性排除。秩一的层正好具有复余维六，因此给十个正则点。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 写 $\alpha=u+v,\beta=uv,\gamma=b+d,\delta=bd$。由 $c(E;z)c(F-E;z)=c(F;z)$ 比较系数，
$$
C_1=\gamma-\alpha,\quad C_2=\delta-\alpha C_1-\beta,
\quad C_3=-\alpha C_2-\beta C_1.
$$
故
$$
C_2^2-C_1C_3=C_2(C_2+\alpha C_1)+\beta C_1^2
=C_2(\delta-\beta)+\beta C_1^2.
$$
令 $p(t)=t^2-\gamma t+\delta$。因为 $u,v$ 都满足 $t^2-\alpha t+\beta=0$，故 $p(u)=\delta-\beta-C_1u,p(v)=\delta-\beta-C_1v$。相乘为
$$
(\delta-\beta)^2-\alpha C_1(\delta-\beta)+\beta C_1^2
=C_2(\delta-\beta)+\beta C_1^2 .
$$
这等于上式；又 $p(u)p(v)=(b-u)(d-u)(b-v)(d-v)$，得到所求恒等式。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 扭转后 $E'=(H^*)^{\oplus3},F'=\mathcal O^3$。取 $h=c_1(H)$，
$$
c(F'-E';z)=(1-hz)^{-3}
=1+3hz+6h^2z^2+10h^3z^3+\cdots.
$$
代入 $a=2$ 的公式，得 $C_2^2-C_1C_3=(36-30)h^4=6h^4$，积分仍六。线丛扭转在每个纤维下保持矩阵的秩，因为局部线丛标架令扭转前后的矩阵相同；核的维数及秩层横截性均不变，故同一退化集应给同一点数。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 每点的核是整个三维纤维，因此 $D_2=X$。关联截面恒为零，其零集为 $\operatorname{Gr}_2(\mathcal O^3)=X\times\operatorname{Gr}_2(\mathbb C^3)$。纤维 $\operatorname{Gr}_2(\mathbb C^3)$ 是二维复流形，故投影不是同构；截面微分恒零而其所在丛的秩为六，所以也不横截零截面。定理 36.2 假设核恰为二维且秩层横截，本例两者均不满足，因而不是反例。它说明不能把全体退化点的集合直接视为预期余维的正则基本类。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 三对指标给出的乘积是
$$
(1-z_2/z_1)(1-z_3/z_1)(1-z_3/z_2).
$$
先乘前两项再乘最后一项，合并消去两项后为
$$
1-z_2/z_1-z_3/z_2+
\frac{z_3^2}{z_1z_2}+\frac{z_2z_3}{z_1^2}
-\frac{z_3^2}{z_1^2}.
$$
另一方面，将三阶 Vandermonde 行列式 $\det(z_i^{3-j})$ 除以 $z_1^2z_2$，其六项恰按同样符号给上述式子。故确实是式 (37.7) 所需的 Laurent 多项式。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 将三阶矩阵按第一行展开，得
$$
\begin{aligned}
\det\begin{pmatrix}C_a&C_{a+1}&C_{a+2}\\ C_{a-1}&C_a&C_{a+1}\\C_{a-2}&C_{a-1}&C_a\end{pmatrix}
={}&C_a^3-2C_{a-1}C_a C_{a+1}\\
&+C_{a-2}C_{a+1}^2+C_{a+2}C_{a-1}^2
-C_{a-2}C_a C_{a+2}.
\end{aligned}
$$
各项的三个下标之和均为 $3a$，所以都是上同调次数 $6a$ 的类，与复余维 $3a$ 相符。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 有 $a=3-3+3=3$，$C_3=h^3$，次数超过三的 $C_4,C_5$ 为零，故 Chern 行列式为下三角，其值 $C_3^3=h^9$。评价基本类为一。此时降秩三就是秩零，即九个齐次一次形式同时为零；一般系数下九个独立方程在十维向量空间有一维公共核，故射影化确为一个点。一般线性形式横截的条件也在这里由独立性直接看到。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 此处 $a=3$；$C_1=4h,C_2=6h^2,C_3=4h^3,C_4=h^4,C_5=0$。代入行列式，
$$
C_3^3-2C_2 C_3 C_4+C_1C_4^2
=(64-48+4)h^9=20h^9.
$$
故积分为二十。根据正则假设每一点权重是正一，从而得到二十个实际点。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 纤维核是 $\ker\varphi_p\oplus0$，维数不变，故退化集相同。新矩阵多一个可逆单位块，Schur 余块仍可取成原来的 $M$，因此对秩层横截性也相同。两丛秩同时增加 $\operatorname{rank}A$，差 $f-e$ 不变，而
$$
c(F\oplus A;z)/c(E\oplus A;z)=c(F;z)/c(E;z).
$$
故 $a=f-e+r$ 及每个 $C_j$ 均不变，行列式相同。这与同一个退化子流形的几何描述吻合。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 两个因子为
$$
P_2(2)=\frac{5!}{2!3!}\cdot\frac{6!}{3!4!}=10\cdot5=50.
$$
而二阶矩阵为
$$
\begin{pmatrix}10&10\\5&10\end{pmatrix},
$$
其行列式 $100-50=50$，两者一致。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 有 $a=6-4+2=4$，所需底空间为 $\mathbb{CP}^8$。公式给
$$
N_2(6,4)=\frac{6!}{4!2!}\cdot\frac{7!}{5!3!}
=15\cdot7=105 .
$$
而降秩三的层复余维为 $3(6-4+3)=15$，降秩四更高。一般参数横截各固定秩层，故这些层在八维底面均不存在，计数确针对秩二的点。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 二项式对称性给
$$
\binom f{f-a+j-i}=\binom f{a+i-j}.
$$
故改变中心为 $f-a$ 得原矩阵转置，行列式不变。若 $a=1$（$f\ge1$），每个乘积因子变为 $(f+i)/(i+1)$，因此
$$
D_m(1)=\prod_{i=0}^{m-1}\frac{f+i}{i+1}
=\binom{f+m-1}{m},
$$
其中 $m=0$ 时空乘积仍为一。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 单步比例正是末因子 $R_m=(f+m-1)!(m-1)!/((a+m-1)!(f-a+m-1)!)$。故
$$
\frac{R_{m+1}}{R_m}
=\frac{(f+m)m}{(a+m)(f-a+m)}
=1-\frac{a(f-a)}{(a+m)(f-a+m)}.
$$
当 $0<a<f$ 时小于一，所以 $R_m$ 严格递减。两个分母因子随 $m$ 增大，故这个相邻单步比例之商严格增大并趋于一。不能由商趋于一立即断言 $R_m$ 趋于一；这里只需要确定相邻比例变化。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 当 $l(p)\ne0$ 时，矩阵为 $l(p)$ 乘所有元素为一的矩阵，因此秩一、核维数二；当 $l(p)=0$ 时秩零、核维数三。所以降秩二集合 $D_2$ 是整个 $\mathbb{CP}^4$，不是六个点。且超平面上有更深的核，退化条件没有预期余维，固定核及横截条件均失败。一般线性矩阵的六点结论依赖参数横截，不能直接解释该特殊矩阵集合的基数。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 由非零一次形式的超平面零点 $Z=\mathbb{CP}^2$ 及其横截性，法导数识别 $N_{Z/X}\cong H|_Z$ 到第一因子，余两个分量为零。故 $K=H^{\otimes2}|_Z\oplus H^{\otimes3}|_Z$。写 $h=c_1(H)$，
$$
\int_Xc_3(V)=\int_Z c_2(K)=\int_Z(2h)(3h)=6 .
$$
直接计算原丛顶次类为 $h\cdot2h\cdot3h=6h^3$，其积分也是六。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 因 $u$ 从不为零，$s(p)=0$ 当且仅当 $\sigma(p)=0$。在此零点集 $Z$ 上，导数满足 $ds=d\sigma\otimes u+\sigma\otimes du=d\sigma\otimes u$。横截性给法丛同构 $N_{Z/X}\cong L|_Z$，而 $u$ 嵌入平凡复线 $\mathcal O$ 到 $W$，故法导数单射、像为 $L|_Z\otimes\langle u\rangle$。商为
$$
K=\left(L\otimes(W/\langle u\rangle)\right)|_Z .
$$
其秩为 $m-1$，正好给原丛 $L\otimes W$ 的超额次数。由 (39.4)，其顶次类的贡献为 $i_!c_{m-1}(K)$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 恒零时 $Z=X$，法丛为零丛，零丛到 $V$ 的映射单射，故干净条件真。$K=V$，包含是恒等，右端 $i_!c_m(K)=c_m(V)$，完全正确。处处非零时零点集为空，回拉的相对 Thom 类没有支撑，故其绝对像 $c_m(V)$ 为零；这也正是存在非零截面时顶次 Euler 类消失的情形。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 两个独立线性方程的公共零集是 $\mathbb{CP}^1$。前两个分量的导数在法丛满射到两个 $H|_Z$，第三分量恒零，故法向导数单射，超额丛为平凡线 $\mathcal O|_Z$。其第一类为零，因此
$$
\int_Xc_3(V)=\int_Zc_1(\mathcal O|_Z)=0.
$$
直接计算时平凡第三因子也使顶次类消失。零点集非空不妨碍顶次类为零。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 零点是 $\ell$ 的唯一零点。在它附近用 $\ell$ 的局部坐标及线丛标架，$s$ 对应 $z^k$。小圆周 $z=\epsilon e^{it}$ 的像的归一化为 $e^{ikt}$，绕数 $k$，即该零点的局部 Euler 贡献。微分在 $z=0$ 为零，而零点法纤维为一维复空间，所以法向导数不单射。虽然零点集是光滑点，干净线性化不适用。全局顶次 Chern 数 $\int_{\mathbb{CP}^1}c_1(\mathcal O(k))=k$ 与局部绕数一致。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 式 (40.8) 中 $n=5,p=q=3,d=2$，超额秩 $5-3-3+2=1$，故 $Q=H|_Z$。交集在底空间中的复余维为三，所以
$$
(i_X)_!c_1(Q)=(i_X)_!(h|_Z)=h[Z]_X=h^4.
$$
两个三维空间的各自对偶类均为 $h^2$，其乘积也是 $h^4$。这里结果不是最高次类，尚需乘一份 $h$ 才可评价于五维底空间基本类。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 此处 $n=4,p=1,q=2,d=1$，超额秩 $4-1-2+1=2$，由 (40.8)，$Q=(H|_Z)^{\oplus2}$。但是 $Z=\mathbb{CP}^1$，复维一，故 $c_2(Q)=h|_Z^2=0$。推出仍为零。而原对偶类乘积 $h^3h^2=h^5$ 在 $\mathbb{CP}^4$ 上也为零。这是非空但超额次数过高的干净交集。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 恒等映射的图像就是对角线，不动集为 $Z=X$，且 $df-I=0$，其核为 $TX$，所以干净。式 (40.10) 给 $Q=TX$；式 (40.11) 给
$$
\int_{X\times X}[\Delta]^2=\int_Xc_n(TX)=\chi(X).
$$
另一边，对角线的法丛为 $(TX\oplus TX)/\operatorname{diag}(TX)\cong TX$，故自交公式 (40.7) 直接给同一结果。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 特征值 $1$ 的二维特征空间给一条 $\mathbb{CP}^1$ 固定分支；特征值 $2$ 与 $3$ 的特征空间分别给一个点。各分支法方向上的特征值比都不为一，故 (40.10) 的商丛同构到分支切丛。于是超额丛秩依次为一、零、零，各贡献为 $\chi(\mathbb{CP}^1)=2$、$1$、$1$。交数合计四，与 $\mathbb{CP}^3$ 的 Euler 特征相同。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 在零点 $df_0=1$，所以 $\ker(df_0-I)$ 是整条复切线，而局部固定集作为点的切空间为零。这违反 (40.9)，不可由一阶法单射作干净线性化。在图像和对角线的法坐标中，差为 $f(z)-z=z^2$；沿小圆绕数为二，故局部交重数为二。单纯说固定集是一个光滑点没有包含这个二阶信息，不能把贡献按一阶横截点的权重一处理。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 取 $h\in H^2(S^2;\mathbb Q)$ 满足 $\int h=1$。$1,h$ 的对偶分别是 $h,1$，所以
$$
\delta=p_1^*h+p_2^*h,\qquad
\gamma_f^*\delta=h+f^*h=(1+D)h .
$$
积分为 $1+D$，与式 (41.4) 的零次、二次两个正号迹一致。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 记 $\omega=a\smile b$，则 $1$ 的对偶为 $\omega$，$\omega$ 的对偶为 $1$；一次基底 $(a,b)$ 的对偶为 $(b,-a)$，因为 $b\smile a=-\omega$。所以
$$
\delta=p_1^*\omega+p_2^*\omega
+p_1^*b\smile p_2^*a-p_1^*a\smile p_2^*b .
$$
一次部分的负号不可省去，它来自分次交换的反对称性，例如图像拉回到恒等映射后一次项为 $ba-ab=-2\omega$，与零次和二次的 $2\omega$ 正好抵消，给 $L(\operatorname{id})=0$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 恒等映射一次上同调矩阵为 $I_{2g}$，迹为 $2g$，拓扑度一，故由 (41.7) 得 $L=2-2g=\chi(\Sigma_g)$。同伦到常值时一次矩阵为零、拓扑度为零，故 $L=1$。后一结果保证至少有一个固定点。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 两个球面的 Lefschetz 数各为 $1-1=0$、$1+3=4$。乘积按 (41.6) 得零。存在固定点的推论只处理非零的情形，故不能由此保证不动点。例如第一因子若选择无固定点的反极映射，则乘积的确无固定点；若第一因子选择一个固定两极的球面反射，则也具有度 $-1$，而第二因子因 $L=4$ 必有固定点，此时乘积存在固定点。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 定向保持给拓扑度一，故由 (41.7)，$L=1-(-3)+1=5$。本章的存在性结论能够断言至少一个不动点；还没有假设不动点孤立、非退化或局部指数绝对值为一，因此不能直接断言恰好五个，也不能仅由该公式得到五个不同点的下界。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 由 (42.4) 得 $L=1+3+9=13$。按支撑大小，大小为一给三个点；大小为二给三个支撑，每个有两个选择，合计六；大小为三给一个支撑及四个选择。总计 $3+6+4=13$。幂映射在固定坐标的局部导数分别为零或三，故所有点非退化且指数一，直接点数和迹完全一致。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 有
$$
I-A=\begin{pmatrix}-1&-1\\-1&0\end{pmatrix},\qquad
\det(I-A)=-1.
$$
所以 $L=-1$，固定点数为 $1$，唯一点是环面的零元，其局部指数 $-1$。由曲面公式也可核对：$A$ 的迹三、行列式一，故 $1-3+1=-1$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 固定点满足 $2x-x\in\mathbb Z^4$，故只有零元。因为 $I-A=-I_4$ 行列式为正一，局部指数 $+1$。第 $k$ 次外幂的迹为 $\binom4k2^k$，所以
$$
L=\sum_{k=0}^4(-1)^k\binom4k2^k=(1-2)^4=1,
$$
与唯一点的指数相同。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 这是与恒等映射同伦的平移，上同调各次作用均为恒等，故 $L=1-2+1=0$。固定方程要求 $y+\alpha=y$ 于 $\mathbb R/\mathbb Z$ 中成立，即 $\alpha\in\mathbb Z$，与题目条件冲突，所以没有不动点。该例也说明 $L=0$ 不会强迫存在固定点。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 第一映射中 $I-dF_0=\operatorname{diag}(-1,1/2)$，行列式 $-1/2<0$，故原点非退化，局部指数为 $-1$。第二映射中 $df_0=I$，$\det(I-df_0)=0$，不能用 (42.3)。但直接按 (42.1)，$z-F(z)=-z^3$ 在圆周上的归一化绕数为三，故局部指数为 $3$。第一例由线性反向确定符号，第二例必须保留三次非线性项。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 次数零拉回为恒等，而 (43.4) 给转移为乘 $d$。次数一两侧都是 $\mathbb Z$，圆周度为 $d$，故 $p^*$ 是乘 $d$；转移若为乘 $t$，则 $td=d$，从而 $t=1$。所以零次转移乘 $d$、一次转移恒等于两个定向生成元的识别。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 覆盖次数为 $m^2$。以两个坐标圆的标准一次生成元为基底，拉回作用在零次、一次、二次分别为 $1,mI_2,m^2$，二次结果也可由杯积自然性得到。再由 $\operatorname{tr}_pp^*=m^2I$，利用这几个整数群无挠，分别解出转移为 $m^2,mI_2,1$。这与零次相加纤维点数及顶次保向积分关系一致。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 底曲面的 Euler 特征为 $2-2\cdot2=-2$，覆盖乘法给 $\chi(Y)=5(-2)=-10$。由于覆盖连通且继承定向，写 $2-2g'=-10$，解得 $g'=6$。这里不需要假设覆盖正则。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 由 (43.8)，$p^*\operatorname{tr}_p b=\sum_g g^*b=0$。有理拉回单射，因此 $\operatorname{tr}_p b=0$。一个群表示中的向量可能在取群平均后消失而本身非零；例如若取任意 $u$，则 $b=u-g^*u$ 的全部群和为零，因为群右乘 $g$ 重新排列全体元素，而若 $g^*u\ne u$ 则 $b$ 非零。转移只保留群平均方向的贡献。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 记两整数类之差为 $a$，自然性给覆盖上的差是 $p^*a$。若其为零，则 (43.4) 给 $da=\operatorname{tr}_pp^*a=0$，所以差是被 $d$ 杀掉的挠类。若 $H^{2k}(X;\mathbb Z)$ 无挠，则 $a=0$，两类在原底空间就相同。若有挠，则仅凭此计算不能判断两类必然相等。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 每个底点的两个覆盖点始终有全局编号，故诱导丛就是 $E_1\oplus E_2$，覆盖符号线平凡，而其行列式为 $\det E_1\otimes\det E_2$，正是范数行列式。转移在此覆盖上将两个分支的同次类相加，因此
$$
\operatorname{tr}_p\operatorname{ch}(E)
=\operatorname{ch}(E_1)+\operatorname{ch}(E_2)
=\operatorname{ch}(E_1\oplus E_2).
$$
无需使用辅助编号覆盖即可核对。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** 覆盖次数为九，原丛秩一，所以诱导丛秩九。根据习题 43.2 的二次转移公式及 (44.6)，其有理第一类等于七乘底环面的定向生成元；由于整数二次群为 $\mathbb Z$ 无挠，这同时确定其整数第一类，故第一 Chern 数为七。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 由 (44.8) 的线丛构造，$S_p^{\otimes2}\cong\mathcal O$。偶数秩 $r=2k$ 时，$S_p^{\otimes r}\cong(S_p^{\otimes2})^{\otimes k}\cong\mathcal O$，只剩范数行列式。奇数秩时该因子同构于 $S_p$，然而 $S_p$ 未必非平凡：例如平凡覆盖全程无需重排，或所有覆盖片单值化置换都是偶置换时，过渡函数恒为一。故奇数秩只说明符号有可能保留，并不保证其非平凡。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** 平凡秩二丛是两份平凡线的直和，双覆盖中每份线的诱导丛为 $\mathcal O\oplus S_p$。故整体为 $\mathcal O^{\oplus2}\oplus S_p^{\oplus2}$。它的第一 Chern 类是 $2c_1(S_p)=0$，虽然 $c_1(S_p)$ 本身是非零二挠类。所有正次有理 Chern 特征均为零，零次特征为秩四，即 $\operatorname{ch}=4$。这也可直接从 $\operatorname{ch}(\mathcal O^{\oplus2})=2$ 和覆盖转移乘二得到。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 由 (44.3)，$p_\oplus(E\otimes p^*A)\cong(p_\oplus E)\otimes A$，对其作 Chern 特征的乘法性即得结论。另一方面，依 (44.6) 使用自然性与乘法性，
$$
\begin{aligned}
\operatorname{ch}(p_\oplus(E\otimes p^*A))
&=\operatorname{tr}_p\bigl(\operatorname{ch}(E)\,p^*\operatorname{ch}(A)\bigr)\\
&=\operatorname{tr}_p\operatorname{ch}(E)\,\operatorname{ch}(A)
=\operatorname{ch}(p_\oplus E)\,\operatorname{ch}(A).
\end{aligned}
$$
第二等号由转移投影公式，且 Chern 特征的次数都为偶数，交换两个因子不产生分次符号。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**解 45.1。** 这里 $2n-1=5$，即 $n=3$，覆盖次数 $m=6$。由 (45.4)，
$$
H^0=H^5=\mathbb Z,\quad H^1=H^3=0,\quad
H^2=H^4=\mathbb Z/6.
$$
其余更高次数为零。$\eta$ 生成二次群，$\eta^2$ 生成四次群，两者各自的加法阶都恰为六。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**解 45.2。** 公式 (45.6) 给 $c_1(E_2)=-2\eta$，其中 $\eta$ 阶为八，所以该类的阶为 $8/\gcd(2,8)=4$。张量 $k$ 次等于 $E_{2k}$，由定理 45.3 它平凡当且仅当 $8\mid 2k$，故最小正整数为四。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**解 45.3。** 由 (45.7)，三根为 $-\eta,-2\eta,-4\eta$，所以
$$
c_1=-(1+2+4)\eta=-7\eta=0,
\quad c_2=(1\cdot2+1\cdot4+2\cdot4)\eta^2
=14\eta^2=0 .
$$
在此空间两次群的生成元均为阶七，故相应系数都是零类；三次 Chern 类因已超过实维五也为零。这个计算只表明这些 Chern 类没有检测出区别，并不独立证明该秩三平坦丛平凡。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**解 45.4。** 该空间上 $c(E)=(1-\eta)^3$。展开给
$$
c_1=-3\eta,\qquad c_2=3\eta^2,\qquad c_3=-\eta^3.
$$
$\eta,\eta^2,\eta^3$ 各为阶六的生成元，所以前两个类非零且阶二，第三个 非零类阶六。所有更高正 Chern 类为零。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**解 45.5。** 根为 $-2\eta,2\eta$，故 $c_1=0$、$c_2=-4\eta^2=0$，因为 $\eta^2$ 的阶为四。因此这两个类都未检测到不平凡。然而表示的循环群生成元在线因子上为 $e^{-\pi i}=-1$ 与 $e^{\pi i}=-1$，不是单位矩阵，故该平坦表示非平凡。平坦表示的同构需要保持其单值化数据；普通向量丛的拓扑同构不一定保平坦联络，而且若干 Chern 类同时为零也不足以直接确定表示或普通丛同构类。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**解 46.1。** 这里 $n=4,m=5$，由 (46.4)，$p_1=4\eta^2$。$\eta^2$ 阶为五，与四互素，故 $p_1$ 阶五非零。$m$ 为奇数且 $n$ 为偶数，$w_2=0$，所以有 Spin 结构。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**解 46.2。** 这里 $n=3,m=6$，故 $p_1=3\eta^2$，其阶为 $6/\gcd(6,3)=2$，非零。$\bar\eta$ 非零（因 $m$ 偶），所以 $w_2=3\bar\eta=\bar\eta\ne0$，没有 Spin 结构。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**解 46.3。** 该空间实维九，整数类 $\eta^2,\eta^4$ 都存在且阶十。由公式
$$
p_1=5\eta^2,\qquad p_2=\binom52\eta^4=10\eta^4=0 .
$$
所以 $p_1$ 非零、阶二；$p_2$ 为零，阶按加法群约定是一。更高 $p_j$ 因次数而为零。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**解 46.4。** 权重 $1,2,3$ 都与七互素，故作用自由。由 (46.9)，
$$
p_1=(1+4+9)\eta_a^2=14\eta_a^2=0,
$$
因为 $\eta_a^2$ 阶七。$m$ 为奇数，故 $\bar\eta_a=0$，$w_2=0$，该带权透镜空间有 Spin 结构。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**解 46.5。** 三权重的模八逆元分别为 $1,3,5$，因为 $1^2=1,3^2=9\equiv1,5^2=25\equiv1\pmod8$。故可选 $b=(1,3,5)$、$c=(1,3,5)$；两个等变幂映射均由这些正次数给出。第一类公式给
$$
p_1=(1+9+25)\eta_a^2=35\eta_a^2=3\eta_a^2 ,
\qquad
w_2=(1+1+1)\bar\eta_a=\bar\eta_a.
$$
$\eta_a^2$ 阶八，三与八互素，故 $p_1$ 阶八非零。$m$ 偶且三权重均奇，约化 $\bar\eta_a$ 非零，所以没有 Spin 结构。

</div>
