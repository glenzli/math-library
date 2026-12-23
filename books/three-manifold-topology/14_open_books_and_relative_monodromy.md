# 第十四章　开书分解：把映射环面的边沿封成书脊

把一叠带边界的曲面沿圆周排开，每翻一整圈，页面可能没有按原样回来。接下来若把同一条边界上的所有页面合拢，那些原本绕角度一圈的路径就可以在书脊旁填成圆盘。这里容易只记住页面上原有的闭路，却漏掉从一条边界连向另一条的弧：即使闭路绕回来以后全都不变，一条弧也可能比原来多绕一圈，给封闭后的三维空间添加新关系。本章用带领圈的模型区分页面、书脊和填充斜率，再从弧扫过的方块精确读出这些关系，并解释为何取相对的两页就能得到一个 Heegaard 分解。

## 14.1 页、书脊和填充圆盘

设 $\Sigma$ 为紧连通有向曲面，属为 $g$，边界有 $b\ge1$ 个分支 $C_0,\ldots,C_{b-1}$。给定保持定向的微分同胚 $\varphi:\Sigma\to\Sigma$，假定它在所有边界的一个领圈上逐点恒等。沿用 (5.1) 的约定，构造
$$
N_\varphi=(\Sigma\times[0,1])/((x,1)\sim(\varphi(x),0)).
$$
时间角 $t$ 取值于 $\mathbb R/\mathbb Z$。每个边界分支对应 $N_\varphi$ 的一个环面 $C_j\times S^1$。将实心环面 $C_j\times D^2$ 沿 $(z,e^{2\pi it})\leftrightarrow[z,t]$ 接上去；记填好的流形为 $M(\Sigma,\varphi)$。这是命题 2.1 的边界领圈粘合，所得流形紧、连通、无边界；取相配的领圈定向便保留自然的整体定向。环面 $C_j\times S^1$ 的**填充子午线**是固定 $z\in C_j$、让 $t$ 转一周，并不是沿 $C_j$ 转一周。

令 $K_j=C_j\times\{0\}$，称 $K=\coprod_j K_j$ 为**书脊**。去掉 $K$ 后有角度映射 $\pi:M(\Sigma,\varphi)\setminus K\to S^1$：在 $N_\varphi$ 上取 $t$，在新接的圆盘去心部分取极角。若将角度限制在不跨接缝的小弧上，$N_\varphi$ 部分是小弧乘 $\Sigma$，再在各页的边界接上一段半径开领圈。跨接缝时用 $\varphi$ 更换页内坐标，并因它在原边界领圈恒等而继续适用。故 $\pi$ 是纤维丛，单条纤维是某页的内部，纤维的闭包称为**页**。它由 $\Sigma$ 及附加的边界领圈组成，仍同胚于 $\Sigma$，公共边界恰为整个 $K$。在书脊邻域，$\pi$ 就是正交圆盘的极角；这比只知道某个补空间能纤维化更具体。

另一种等价模型是先取 $N_\varphi$，再对每个 $z\in\partial\Sigma$ 将整圈 $\{z\}\times S^1$ 压成一点。为核对两模型，在原边界的领圈 $\partial\Sigma\times[0,\varepsilon]$ 上作极坐标：在半径零处压去角度后，领圈的商就是 $\partial\Sigma$ 乘圆盘。附加实心环面的模型只是比前者多出一截半径，通过线性的半径重参数化即可对齐，外侧领圈接缝可固定。压缩描述适合看页面如何相接；显式实心环面描述适合辨认哪条圈被填盘。

## 14.2 相对链的回位差

同调系数均为 $\mathbb Z$。设 $a$ 是 $\Sigma$ 上的一维相对链，$\partial a$ 支持于 $\partial\Sigma$。因为 $\varphi$ 固定边界，
$$
\partial(\varphi_\#a-a)=\varphi_\#(\partial a)-\partial a=0.
$$
若把 $a$ 换成同一相对同调类的代表，改变量形如 $\partial E+d$，其中 $E$ 是曲面上的二链，$d$ 是边界内的一链。应用 $\varphi_\#-\mathrm{id}$ 后，$d$ 的贡献为零，其余为一条绝对边界。故下列**相对回位差**确实定义在相对同调上：
$$
\Delta_\varphi:H_1(\Sigma,\partial\Sigma)\longrightarrow H_1(\Sigma),
\qquad
[a]\longmapsto[\varphi_\#a-a].
\tag{14.1}
$$
对原本就在页内闭合的链，它只记录 $\varphi_*-\mathrm{id}$；跨边界的弧则提供后者读不出来的信息。

**定理 14.1（开书的一阶同调）。** 页内包含诱导同构
$$
H_1(M(\Sigma,\varphi))\cong
H_1(\Sigma)/\operatorname{im}\Delta_\varphi .
\tag{14.2}
$$
若 $b=1$，可以只取绝对同调的差 $\varphi_*-\mathrm{id}$；若 $b>1$，一般不能去掉相对链。

**证明。** 取 $p_j\in C_j$，令 $\tau_j$ 为在 $p_j$ 处随时间角正向绕一圈的闭路。先对 $N_\varphi$ 用第 5.2 节的同调计算。该计算只在两个底圆弧上拆成纤维的积，并用同样的两次包含，故对这里带边界的 $\Sigma$ 原样成立。由于 $\tau_0$ 的底圆绕数是 $1$，自由方向由它分裂，于是
$$
H_1(N_\varphi)
=\bigl(H_1(\Sigma)/(\varphi_*-\mathrm{id})H_1(\Sigma)\bigr)
 \oplus \mathbb Z[\tau_0] .
$$
对 $j\ge1$，选一条从 $p_0$ 到 $p_j$ 的页内定向弧 $\alpha_j$。矩形 $(s,t)\mapsto[\alpha_j(s),t]$ 的有向边给出链 $\alpha_j+\tau_j-\varphi_\#\alpha_j-\tau_0$，因此 $[\tau_j]-[\tau_0]$ 就是 $[\varphi_\#\alpha_j-\alpha_j]$ 在 $H_1(N_\varphi)$ 中的像。

再在每个边界环面接实心环面。Mayer–Vietoris 中，边界环面的经线沿 $C_j$，映到新实心环面的一次同调生成元，所以这些新生成元可用旧空间中的边界经线消掉；而子午线 $\tau_j$ 在新实心环面中为零，故添加的正好是 $[\tau_j]=0$。在零次部分，每个边界环面连到一个各自不同的新实心环面，故 $H_0$ 的包含之差在这些分支上为单射，没有额外的一次生成元。于是填充先杀掉 $[\tau_0]$，再把每个 $\Delta_\varphi[\alpha_j]$ 杀掉。

最后，曲面对的正合列给出
$$
H_1(\Sigma)\longrightarrow H_1(\Sigma,\partial\Sigma)
\overset{\partial}{\longrightarrow}
\ker\bigl(H_0(\partial\Sigma)\longrightarrow H_0(\Sigma)\bigr)
\longrightarrow0 .
$$
核内的自由基是 $[p_j]-[p_0]$，由这些 $\alpha_j$ 的相对类映出。于是绝对链和所选相对弧生成整个相对群，恰给出 (14.2) 列出的全部关系。若 $b=1$，核为零，不需相对弧。$\square$

**例 14.2（单边界页的两种回位）。** 取一次穿孔环面，页内一次同调为 $\mathbb Z^2$。恒等回位给 $H_1(M)=\mathbb Z^2$。若某个回位在这组基上的矩阵是 $\begin{pmatrix}1&1\\0&1\end{pmatrix}$，则只增加第一基向量为零这一条关系，故 $H_1(M)=\mathbb Z$。这个矩阵可由下一章所述的一次扭转（按相交曲线与方向选择）实现。单边界消除了跨边界弧的关系，不等于消除了页内闭路的变化。

## 14.3 两张相对的页给出 Heegaard 分解

**定理 14.3（双页与手柄体）。** 取角度 $0$ 和 $1/2$ 的两张闭页。它们沿书脊相接，组成闭有向曲面 $H$，把 $M(\Sigma,\varphi)$ 分成两个属 $2g+b-1$ 的手柄体。因此这个三维流形有一个属为 $2g+b-1$ 的 Heegaard 分解。这个数是该分解的属，未断言它在所有 Heegaard 分解中最小。

**证明。** 在书脊处，两页对应圆盘上的一对相反半径，合起来成为一条直径，因此页的并在局部是曲面，且两侧分别对应半圆盘。在两段闭角区间的各自内部，映射环面的切开版是 $\Sigma\times I$；端点是两张不同的页，即使其中一端位于时间接缝，也只用 $\varphi$ 给那端换标签。于是按边界圈压缩的模型，每个闭半空间同胚于
$$
(\Sigma\times[-1,1])/\bigl((x,s)\sim(x,s')\ \text{若 }x\in\partial\Sigma\bigr).
$$
说明这一商本身是 $\Sigma\times[-1,1]$ 的另一种边界形状即可。在页的边界领圈上，用 $r\in[0,\varepsilon]$ 表示离边界的坐标，映射 $(r,s)\mapsto(r,rs)$ 把截面压成一个闭三角形。该三角形同胚于矩形 $[0,\varepsilon]\times[-1,1]$，可以让 $r=\varepsilon$ 的一整条边按 $s$ 参数原样对应：沿两个外边界给出这样的边界同胚，再以各截面内部一点为中心按线段向内部延拓。对每个边界圈使用同一截面同胚，再粘回 $r\ge\varepsilon$ 的部分，就得到所需的乘积。这样既照顾了被压缩的书脊，也没有把外侧页内坐标打乱。

连通有向紧曲面 $\Sigma$ 有一份由一个盘加 $2g+b-1$ 条一维把手（二维带状区域）组成的分解。与区间相乘后，盘变成三球，带状区域变成三维一把手，故每一侧确为相应属的手柄体。两页之并也是曲面 $\Sigma$ 的双化；其 Euler 特征数为 $2\chi(\Sigma)$，因为粘合边界是若干圆、Euler 特征数为零，所以 $H$ 的属是 $1-\chi(\Sigma)=2g+b-1$，与手柄体计算相符。$\square$

本章的结论是给定页和回位，如何构造封闭流形、怎样求其一阶同调并找到一个 Heegaard 分解。它不要求先知道哪些流形可由开书表示。下一章用圆环说明为什么两个边界时必须保留相对弧。

对照阅读：John B. Etnyre，[Lectures on open book decompositions and contact structures](https://arxiv.org/abs/math/0409402)，关于抽象开书及其与几何开书的关系。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在 $S^3=\{(z,w)\in\mathbb C^2:|z|^2+|w|^2=1\}$ 中，以 $w=0$ 为书脊，在其补集上取映射 $w/|w|$。直接辨认页和回位，并说明这与抽象圆盘恒等开书的粘合相符。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 对属一且有两个边界分支的页取恒等回位。算 $H_1(M)$ 与双页 Heegaard 曲面的属。若允许使用第 4 章的 Heegaard 同调呈示，证明本例的分解已是最小属。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 固定 $p_0,p_j$ 后改用另一条弧 $\alpha'_j$。证明由它添加的关系 $\Delta_\varphi[\alpha'_j]$ 在已取绝对闭路回位差的商群中与旧关系相同。若 $b=1$，为什么不能仍凭这点断言 $\Delta_\varphi=0$？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 在一次穿孔环面的基 $(u,v)$ 上，设回位作用为 $Au= u+v$、$Av=2u+3v$。求 $H_1(M)$，并指出哪一页内闭路代表非零元素。仅凭所得同调能否说这个流形与 $M(2,1)$ 同胚？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 设 $\varphi,\psi$ 经一条在固定边界领圈上恒等的同位相连。通过在时间 $t$ 的页面上应用一个随 $t$ 变化的自同胚，构造 $M(\Sigma,\varphi)$ 到 $M(\Sigma,\psi)$ 的保页面角度同胚，并显式检查时间接缝。

</div>
