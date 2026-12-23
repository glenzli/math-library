# 第十六章　把外梯度的尺换成 Bregman 距离，哪一步仍能相消

在概率单纯形里，用欧氏尺量一步，常要把得到的向量重新投影成概率。另一种尺直接让坐标乘上指数因子再归一化，更符合「分量不能为负、总和必须为一」的约束。本章证明，外梯度的两步并不依赖欧氏直角关系：只要新尺有一个三点恒等式，按同一个旧点出发的预测与校正仍可接好，每轮都会留下一项能在时间上相消的距离差。

## 16.1 三点式与近端更新

让 $K$ 是有限维实赋范空间中的非空紧凸集，使用范数 $\|\cdot\|$、对偶范数 $\|\cdot\|_*$ 和配对 $\langle\cdot,\cdot\rangle$。先设 $\psi$ 在 $K$ 的邻域连续可微，且在 $K$ 上满足
$$
D_\psi(u,z)=\psi(u)-\psi(z)-\langle\nabla\psi(z),u-z\rangle
\ \ge\ \tfrac12\|u-z\|^2 .
$$
这是本文采用的强凸归一化。$D_\psi$ 的第二个参数是线性化的基点；它一般不对称，也不需满足三角不等式。给锚点 $z$ 和对偶向量 $g$，定义
$$
P_z(g)=\arg\min_{u\in K}\{\langle g,u\rangle+D_\psi(u,z)\}.
$$
目标连续且强凸，极小点存在且唯一。

**命题 16.1（三点近端不等式）。** 若 $w=P_z(g)$，则任意 $u\in K$ 满足
$$
\langle g,w-u\rangle
\le D_\psi(u,z)-D_\psi(u,w)-D_\psi(w,z).
\tag{16.1}
$$

**证明。** 在凸集上沿从 $w$ 指向 $u$ 的线段作一阶变化，极小性给 $\langle g+\nabla\psi(w)-\nabla\psi(z),u-w\rangle\ge0$。而展开三个 Bregman 距离，右侧恰为 $\langle\nabla\psi(w)-\nabla\psi(z),u-w\rangle$，即得不等式。

## 16.2 为什么预测和校正锚在同一点

设 $F:K\to E^*$ 单调且 $L$-Lipschitz，意即
$$
\langle F(v)-F(u),v-u\rangle\ge0,\qquad
\|F(v)-F(u)\|_*\le L\|v-u\|.
$$
下面取正的 Lipschitz 上界 $L$，常值算子也可任选这样的上界。Mirror–Prox 一轮是
$$
w=P_z(\eta F(z)),\qquad z^+=P_z(\eta F(w)).
\tag{16.2}
$$
第二步用预测点审视 $F$，却仍从旧点 $z$ 出发。为看清原因，先给两个任意对偶向量 $g,h$，写 $w=P_z(g)$、$z^+=P_z(h)$。分别对第二步取试探点 $u$，对第一步取试探点 $z^+$；两条式（16.1）相加给
$$
\begin{aligned}
\langle h,w-u\rangle
&=\langle h,z^+-u\rangle+\langle g,w-z^+\rangle
  +\langle h-g,w-z^+\rangle\\
&\le D_\psi(u,z)-D_\psi(u,z^+)-D_\psi(z^+,w)-D_\psi(w,z)
    +\langle h-g,w-z^+\rangle .
\end{aligned}
\tag{16.3}
$$
中间的 $D_\psi(z^+,z)$ 一正一负精确抵消。若把校正锚到 $w$，这里就不是这组可抵消的项。

**定理 16.2（确定性加权平均的 Minty 缺口）。** 用 $0<\eta_t\le1/L$ 跑式（16.2），$t=0,\ldots,N-1$，得到 $z_t,w_t$。令 $S_N=\sum_{t<N}\eta_t$、$\bar w_N=S_N^{-1}\sum_{t<N}\eta_t w_t$。则
$$
G(\bar w_N)\le\frac{\Omega_0}{S_N},\qquad
G(v)=\sup_{u\in K}\langle F(u),v-u\rangle,\qquad
\Omega_0=\sup_{u\in K}D_\psi(u,z_0).
\tag{16.4}
$$

**证明。** 将 $g=\eta_t F(z_t), h=\eta_t F(w_t)$ 代入式（16.3）。尾项不超过
$$
\eta_t L\|w_t-z_t\|\,\|w_t-z_{t+1}\|
\le\tfrac12(\|w_t-z_t\|^2+\|w_t-z_{t+1}\|^2),
$$
被两个负的 Bregman 距离吸收。于是 $\eta_t\langle F(w_t),w_t-u\rangle\le D_\psi(u,z_t)-D_\psi(u,z_{t+1})$。单调性使 $\langle F(u),w_t-u\rangle\le\langle F(w_t),w_t-u\rangle$。对固定 $u$ 加总，乘积配对内左边化为 $S_N\langle F(u),\bar w_N-u\rangle$，右边只剩初值减终值。去掉非负终值，再对 $u$ 取上确界即可。

$G(v)\ge0$（取 $u=v$）；并且 $G(v)=0$ 恰表示 $v$ 解通常的变分不等式 $\langle F(v),u-v\rangle\ge0$ 对每个 $u\in K$。从通常的形式到 $G(v)=0$ 用单调性；反向取 $u=v+\tau(q-v)$，除以 $\tau>0$ 后令 $\tau\downarrow0$，用连续性得到对任意 $q\in K$ 的通常形式。这里的速率是对预测点的平均，不是对最后单个校正点的保证。原始方法见 [Nemirovski 2004](https://doi.org/10.1137/S1052623403425629)。

## 16.3 单纯形上的指数更新

在单纯形 $\Delta_m$ 上取 $\psi(z)=\sum_i z_i\log z_i$，用 $0\log0=0$ 连续延拓，从正坐标锚点 $z$ 出发。对任意 $u\in\Delta_m$，$D_\psi(u,z)=\sum_i u_i\log(u_i/z_i)$，且
$$
D_\psi(u,z)\ge\tfrac12\|u-z\|_1^2 .
$$
确实，若路径上的坐标都正，设 $d=u-z$，在 $x=z+td$ 处沿路径的二阶导为 $\sum_i d_i^2/x_i\ge(\sum_i|d_i|)^2$，最后一步是 Cauchy–Schwarz 与 $\sum_i x_i=1$。利用 Taylor 积分余项得到强凸下界，端点坐标可以由内点连续逼近。

**命题 16.3（熵近端式与矩阵博弈证书）。** 熵近端更新为
$$
P_z(g)_i=\frac{z_i e^{-g_i}}{\sum_j z_j e^{-g_j}}.
\tag{16.5}
$$
对行方最小化、列方最大化的矩阵博弈 $x^{\mathsf T}Ay$，在 $K=\Delta_m\times\Delta_n$ 上用两份熵之和、范数 $\|(x,y)\|=(\|x\|_1^2+\|y\|_1^2)^{1/2}$。设 $M=\max_{ij}|A_{ij}|>0$，从两份均匀分布开始，每轮取 $\eta=1/M$，则预测点的平均 $(\bar x,\bar y)$ 满足
$$
\max_{y'\in\Delta_n}\bar x^{\mathsf T}Ay'
-\min_{x'\in\Delta_m}{x'}^{\mathsf T}A\bar y
\le \frac{M(\log m+\log n)}{N}.
\tag{16.6}
$$

**证明。** 对式（16.5）的候选 $w$，设归一化分母 $Z=\sum_i z_i e^{-g_i}$，代入可得 $\langle g,u\rangle+D_\psi(u,z)=D_\psi(u,w)-\log Z$，它恰在 $u=w$ 取得最小。所有更新点仍正；因此尽管 $\psi$ 在零坐标不微分，式（16.1）的梯度只需在正坐标的基点和更新点使用，$u$ 在边界也可由连续性代入。两份强凸下界相加仍给规定范数上的下界。博弈的算子 $F(x,y)=(Ay,-A^{\mathsf T}x)$ 是单调的，因为差向量上的自配对恰为零。由 $\|Av\|_\infty\le M\|v\|_1$ 及转置的同类估计，在乘积对偶范数中可取 $L=M$。代入 Minty 缺口得到
$$
\langle F(x',y'),(x,y)-(x',y')\rangle=x^{\mathsf T}Ay'-{x'}^{\mathsf T}Ay ,
$$
故其上确界就是左侧博弈缺口。每份熵到均匀分布的距离至多为 $\log m$ 或 $\log n$，因为 $\sum_i u_i\log u_i\le0$。式（16.4）即给出结论。当 $M=0$，博弈缺口直接为零，不必选倒数步长。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 取 $\psi(z)=\tfrac12\|z\|_2^2$，证明（16.2）变成欧氏投影外梯度。再在不触及约束的一维情形 $F(z)=z$ 比较校正仍锚在 $z$ 和改锚在 $w$ 的结果。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在无约束的一轮中，令 $F(z)=Jz$，其中 $J$ 为平面逆时针旋转九十度的矩阵，仍用欧氏 $\psi$。求校正点的平方范数相对初值的比。对 $0<\eta\le1$，什么时候严格下降？

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 在 $\Delta_2$ 上，由均匀锚点应用 $g=(0,\log3)$ 的熵近端更新。求更新值，并核对 $u=(1,0)$ 到原锚点的熵距离与强凸下界。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 令矩阵博弈 $A=I_2$，$x=(3/4,1/4),y=(1/3,2/3)$。算出其 Minty 缺口，再给出一组零缺口策略。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 若两次实际近端更新各自只满足一阶不等式，允许右边有 $-\varepsilon_t^{(1)}$、$-\varepsilon_t^{(2)}$ 的误差，推导式（16.4）新增的项。假设误差界对所有试探点都成立。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
