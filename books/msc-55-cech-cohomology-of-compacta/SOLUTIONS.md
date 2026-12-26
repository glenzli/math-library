# 习题解答

## 第一章

<div data-mb-solution="cec01-two-refinement-choices-answer" data-mb-for="cec01-two-refinement-choices">

**解答 1.1。** 依题目顺序把粗覆盖编号为 $0,1$，细覆盖编号为 $u,v,w$。两端成员互不相交，中间成员分别与两端相交，故细神经有边 $[u,v]$ 和 $[v,w]$。粗神经有一条边 $[0,1]$，因为两个成员相交。细覆盖两端必须依次送到 $0,1$，中间成员同时包含于两个粗成员。因此两种指派为

$$
 (r(u),r(v),r(w))=(0,0,1),\qquad
 (s(u),s(v),s(w))=(0,1,1).
$$

在边 $[u,v]$ 上，$r_\#$ 给零而 $s_\#$ 给 $[0,1]$。在 $[v,w]$ 上，$r_\#$ 给 $[0,1]$ 而 $s_\#$ 给零。棱柱算子满足 $P_0[v]=[0,1]$，$P_0[u]=P_0[w]=0$，并且因目标没有二维单纯形而有 $P_1=0$。所以在前一边上 $(P_0\partial)[u,v]=[0,1]$，后一边上 $(P_0\partial)[v,w]=-[0,1]$，正是 $s_\#-r_\#$。在顶点上，$\partial P_0[v]=[1]-[0]$，两端为零，也与两个映射的差吻合。

</div>

<div data-mb-solution="cec01-spurious-cycle-answer" data-mb-for="cec01-spurious-cycle">

**解答 1.2。** 三个二元集两两相交，三者之交为空，所以神经是三角形的边界。沿三条边的循环方向记录一个整数上链。因为没有二维单纯形，每个这样的上链都闭合。零上链的差在三条边上相加为零。反过来，给定和为零的三条边值，从一个顶点值取零开始沿前两边累加，第三边的差即由和为零补上。因此一次群为 $\mathbb Z$，同构取三个边值的和。

含 $\{a\},\{b\},\{c\}$ 的单点覆盖细化这个二元集覆盖，且神经没有边，故上述一次类在这一级全变为零。事实上单点覆盖细化 $X$ 的任一覆盖，单独就构成共尾族。其三个孤立顶点各给一个独立的零次整数，所以 $\check H^0(X;\mathbb Z)=\mathbb Z^3$，且 $\check H^1(X;\mathbb Z)=0$。

</div>

<div data-mb-solution="cec01-prism-orientation-answer" data-mb-for="cec01-prism-orientation">

**解答 1.3。** 棱柱公式的两项给

$$
 P_1[u,v]=[0,2,2]-[0,1,2]=-[0,1,2],\qquad
 P_0[u]=[0,2],\quad P_0[v]=[1,2].
$$

所以 $\partial P_1[u,v]=-[1,2]+[0,2]-[0,1]$，而 $P_0\partial[u,v]=[1,2]-[0,2]$。相加得 $-[0,1]$。这正是 $s_\#[u,v]-r_\#[u,v]$，因为 $s$ 把两端都送到 $2$，使其边的括号为零。

</div>

<div data-mb-solution="cec01-small-open-covers-answer" data-mb-for="cec01-small-open-covers">

**解答 1.4。** 给定有限开覆盖 $\mathcal U$，对每个 $x\in X$ 选一个包含它的 $U_i$。由开放性取 $0<r_x<\varepsilon/2$ 使开球 $B(x,r_x)$ 包含于 $U_i$。球内任意两点的距离小于 $2r_x$，所以该球直径至多 $2r_x<\varepsilon$。紧性从这些球中给出有限子覆盖。每个球仍包含于选定的 $U_i$，所以得到的覆盖在所给族里并细化 $\mathcal U$。这正是共尾性的要求。

</div>

<div data-mb-solution="cec01-constant-pullback-answer" data-mb-for="cec01-constant-pullback">

**解答 1.5。** 常值映射分解为 $X\to\{*\}\to Y$，由命题 1.6，拉回依次通过点的上同调。单成员覆盖 $\{\{*\}\}$ 本身是点的共尾族，神经只有一个顶点，所以点的正次数群为零，$f^*$ 在正次数为零。

在零次，覆盖上代表类的余循环 $c$ 在每个顶点 $i$ 上给一个值 $c_i$。任意两个包含 $y$ 的 $U_i,U_j$ 有公共点 $y$，若编号不同，神经中便有边 $[i,j]$。余循环条件给 $c_i=c_j$，记公共值为 $b$。拉回覆盖的所有保留成员均为 $X$，因此拉回余循环处处取值 $b$。再比较单成员覆盖 $(X)$，拉回是由该覆盖上的整数 $b$ 所代表的常值类。

</div>

## 第二章

<div data-mb-solution="cec02-nonsurjective-nerve-answer" data-mb-for="cec02-nonsurjective-nerve">

**解答 2.1。** $Y$ 的两个覆盖成员交于 $\{b\}$，因此神经为一条边。零次余循环要求两端整数相同，所以其 $H^0=\mathbb Z$。在 $X$ 上，两个原像为互不相交的 $\{a\}$ 与 $\{c\}$，神经为两个孤立顶点，$H^0=\mathbb Z^2$。拉回把一个公共值 $k$ 送到 $(k,k)$。边消失是因为原交点 $b$ 不在包含映射的像内。

</div>

<div data-mb-solution="cec02-explicit-cylinder-answer" data-mb-for="cec02-explicit-cylinder">

**解答 2.2。** $\pi_0=m_2\circ m_2\circ\pi_2$，而 $m_2\circ m_2(z)=z^4$。所以所求交集等于 $\pi_2^{-1}(W)$，其中

$$
 W=V\cap\{z:z^4\in U\}.
$$

对 $z\in V$ 取唯一角坐标 $-1/8<t<1/8$。这时 $-1/2<4t<1/2$。在这个区间中，$e^{2\pi\mathrm{i}(4t)}$ 落在 $U$ 恰当 $0<4t<1/2$，即 $0<t<1/8$。因此 $W=\{e^{2\pi\mathrm{i}t}:0<t<1/8\}$。

</div>

<div data-mb-solution="cec02-localization-generators-answer" data-mb-for="cec02-localization-generators">

**解答 2.3。** 定理 2.2 的同构把 $\pi_n^*$ 的像写成 $p^{-n}\mathbb Z$。它包含于 $p^{-(n+1)}\mathbb Z$，但 $1/p^{n+1}$ 不在 $p^{-n}\mathbb Z$，因为若 $1/p^{n+1}=a/p^n$ 就要求整数 $a$ 等于 $1/p$。任取一个元素 $b/p^n$，它生成的全部整数倍都在 $p^{-n}\mathbb Z$，因此得不到 $1/p^{n+1}$。所以全群不是循环群。

</div>

<div data-mb-solution="cec02-varying-circle-degrees-answer" data-mb-for="cec02-varying-circle-degrees">

**解答 2.4。** 各连接映射仍满射，圆的比较把第 $n$ 个上同调箭头写成乘 $d_n$。将第 $n$ 级代表 $a\in\mathbb Z$ 送到 $a/D_n$。相邻代表给同一分数，因为 $D_{n+1}=D_nd_n$。若 $a/D_n=b/D_m$，取 $N\ge n,m$ 并乘 $D_N$，得到两者在第 $N$ 级的像相等，所以由此得到到有理数的单射。其像为 $\bigcup_{n\ge0}D_n^{-1}\mathbb Z$。

交替取 $2,3$ 时有 $D_{2k}=6^k$、$D_{2k+1}=2\cdot6^k$。后一个数整除 $D_{2k+2}=6^{k+1}$，所以每个奇数级的子群包含在下一偶数级内。取所有偶数级的并便得 $\mathbb Z[1/6]$。

</div>

<div data-mb-solution="cec02-singular-comparison-answer" data-mb-for="cec02-singular-comparison">

**解答 2.5。** 取任意基点 $x=(x_n)_n\in\Sigma_p$，设回路的第 $n$ 个坐标为 $\gamma_n:[0,1]\to S^1$。因为 $x_n=x_{n+1}^p$，逐坐标除以 $x_n$ 得到满足同一兼容关系、起终点均为 $1$ 的圆回路。用覆盖 $t\mapsto e^{2\pi\mathrm{i}t}$ 的路径提升，唯一选定连续的实函数 $u_n$，满足 $u_n(0)=0$ 和 $e^{2\pi\mathrm{i}u_n(t)}=\gamma_n(t)/x_n$。路径提升是 Hatcher 命题 1.30 后取参数空间为单点的情形。[Hatcher，命题 1.30 与路径提升](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf#page=40)

兼容关系给 $u_n(t)-p u_{n+1}(t)\in\mathbb Z$。这个连续整数值函数在 $0$ 处为零，故恒为零。由于回到基点，每个 $u_n(1)$ 是整数，而 $u_0(1)=p^n u_n(1)$ 对所有 $n$ 成立。能被每个 $p^n$ 整除的整数只有零，故所有 $u_n(1)=0$。现在

$$
 H(t,s)=\bigl(x_n e^{2\pi\mathrm{i}(1-s)u_n(t)}\bigr)_{n\ge0}
 \qquad(0\le t,s\le1)
$$

因各坐标连续而在乘积中连续，且 $u_n=p u_{n+1}$ 保证像落在 $\Sigma_p$ 中。它在 $s=0$ 为原回路，在 $s=1$ 为常回路。每个 $s$ 的路径都从 $x$ 出发并回到 $x$，所以同伦固定端点且留在 $x$ 的道路分支里。

各道路分支的基本群都平凡。一维 Hurewicz 定理在每个道路连通分支上给 $H_1^{\mathrm{sing}}=0$。任一奇异单纯形的像道路连通，故全空间的奇异链复形是各道路分支链复形的直和，边界逐分支作用。于是 $H_1^{\mathrm{sing}}(\Sigma_p;\mathbb Z)=0$，且 $H_0^{\mathrm{sing}}$ 是以道路分支为基的自由阿贝尔群，因为每个非空道路连通分支的零次同调为 $\mathbb Z$。泛系数定理在一次的左项因 $H_0$ 自由而消失，右项因 $H_1=0$ 而消失，故 $H^1_{\mathrm{sing}}(\Sigma_p;\mathbb Z)=0$。正文算得同一空间的 Čech 一次群为非零的 $\mathbb Z[1/p]$。[Hatcher，定理 2A.1](https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf#page=70) [Hatcher，定理 3.2](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=11)

</div>
