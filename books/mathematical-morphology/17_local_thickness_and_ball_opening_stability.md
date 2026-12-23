# 第十七章　测一个地方有多厚，为什么圆心可以挪开

在一个圆形图案里，越靠近边界，点到背景的距离越小，但人们不会因此说：同一只圆在中心很厚，在四周的每一个点都薄得几乎没有。原因是“把圆心固定在这里能放多大”和“能盖到这里的圆有多大”问的是两件事。本章先用后一种量定义局部厚度，再证明按厚度筛区域与球形开运算的准确关系。最后比较两幅稍有差别的图形：既说明半径门槛要放宽多少，也说明经过筛选的区域在位置上允许移动多远。

## 17.1 不固定中心的最大半径

仍令 $\Omega\subset\mathbb R^d$ 为非空有界开集，$u(x)=\operatorname{dist}(x,\mathbb R^d\setminus\Omega)$。对任意 $x\in\mathbb R^d$，定义**覆盖半径**
$$
\tau_\Omega(x)=
\max\bigl(\{u(y):y\in\overline\Omega,\ |x-y|\le u(y)\}\cup\{0\}\bigr).
$$
在 $\Omega$ 上，局部厚度是 $2\tau_\Omega(x)$。这里允许 $x$ 在覆盖球的球面上，但球的内部必须落在 $\Omega$；因而在 $\Omega$ 的边界上，这个闭球约定也可能给出正值，不表示背景已经成了前景。局部厚度的三维图像定义可对照 [Hildebrand 与 Rüegsegger 的原论文](https://doi.org/10.1046/j.1365-2818.1997.1340694.x)。

**命题 17.1（覆盖半径可由极大内球计算）。** 上述最大值存在；对 $x\in\Omega$，有 $\tau_\Omega(x)\ge u(x)>0$。若 $\tau_\Omega(x)>0$，最大值由某个极大内球的半径取到。

**证明。** 候选中心满足一个关于 $y$ 的闭条件，且限制在紧致的 $\overline\Omega$ 内。候选不空时，连续函数 $u$ 取到最大值；若候选为空则按定义给零。取 $y=x\in\Omega$ 说明下界。正的最大值由某个开内球 $B(y,u(y))$ 给出；定理 16.2 将它包含于极大内球中。取闭包后包含仍成立，所以新球也覆盖 $x$。其半径至少是原最大值，也不可能更大，否则原中心不取到最大值，故正好相等。

例如 $\Omega=B(0,R)$ 时，中心球覆盖整个 $\overline\Omega$，而没有半径大过 $R$ 的内球，所以 $\tau_\Omega=R$ 在整个闭球上恒定；$u(x)$ 在闭球上却等于 $R-|x|$。

## 17.2 厚度门槛与开运算：等式差一个闭包

对 $t>0$ 定义中心集合 $Y_\Omega(t)=\{y:u(y)\ge t\}$。令
$$
\gamma_t(\Omega)=\bigcup_{y\in Y_\Omega(t)} B(y,t),\qquad
T_\Omega(t)=\{x:\tau_\Omega(x)\ge t\}.
$$
这里 $\gamma_t$ 是球形开运算：先找能放半径 $t$ 开球的中心，再将同半径球铺回。例题中会看到 $T_\Omega(t)$ 和 $\gamma_t(\Omega)$ 在个别球面点并不相同。

**定理 17.2（厚度层的精确表示）。** 对每个 $t>0$，
$$
T_\Omega(t)=Y_\Omega(t)+\overline B(0,t)=\overline{\gamma_t(\Omega)}.
$$
若不存在半径至少 $t$ 的内球，三者均为空；非空时这个集合是紧的。因而 $\tau_\Omega$ 在 $\mathbb R^d$ 上上半连续。

**证明。** 依定义和最大值的存在，$T_\Omega(t)$ 是所有满足 $u(y)\ge t$ 的 $\overline B(y,u(y))$ 的并。给定这样的球，记 $s=u(y)$。半径 $t$ 的开球若中心在 $\overline B(y,s-t)$ 中，由三角不等式可知其内部落在 $B(y,s)\subset\Omega$，故这些中心都在 $Y_\Omega(t)$。而 $\overline B(y,s)$ 上的任一点 $x$，都能沿 $y$ 至 $x$ 的线段找一点 $z$，使 $|z-y|\le s-t$、$|x-z|\le t$；具体可走到离 $y$ 为 $\min\{|x-y|,s-t\}$ 处。这给出 $T_\Omega(t)\subseteq Y_\Omega(t)+\overline B(0,t)$。反向，若 $z\in Y_\Omega(t)$ 且 $|x-z|\le t$，便有 $|x-z|\le u(z)$，所以 $\tau_\Omega(x)\ge t$。

连续函数 $u$ 的上水平集 $Y_\Omega(t)$ 闭且有界，它与闭球之和是紧集（空集情况直接成立）。该紧集包含 $\gamma_t(\Omega)$，也包含于 $\overline{\gamma_t(\Omega)}$，因为每个半径 $t$ 闭球是同心开球的闭包。所求等式成立。对每个正 $t$，上水平集 $T_\Omega(t)$ 因而闭；对 $t\le0$，上水平集是整个空间。这就证明上半连续。

**例题 17.3（方块里能放多大圆）。** 取 $\Omega=(-1,1)^2$。$0<t\le1$ 时，$Y_\Omega(t)=[-(1-t),1-t]^2$，其半径 $t$ 的闭邻域是一个切掉四角的圆角方形。对 $x=(s,s)$、$0\le s<1$，到 $Y_\Omega(t)$ 的距离是 $\sqrt2(s-1+t)_+$，其中 $z_+=\max(z,0)$。因此
$$
\tau_\Omega((s,s))
=\min\{1,(2+\sqrt2)(1-s)\}.
$$
这个式子先看是否还有放得下的圆：$t$ 不能超过一。再由定理 17.2 要求 $\sqrt2(s-1+t)_+\le t$，它等价于 $(1-1/\sqrt2)t\le 1-s$，由此读出最大半径。靠近方角时，点的中心深度是 $1-s$，覆盖半径却约为它的 $3.41$ 倍，因为圆心可以向方块内部移动。

## 17.3 背景扰动后，半径和坐标分别怎样变

对非空闭背景集 $F,G$，记 $\operatorname{dist}(x,F)=u_F(x)$，定义
$$
d_{\mathrm H}(F,G)=
\max\{\sup_{p\in F}u_G(p),\ \sup_{q\in G}u_F(q)\}.
$$
背景可以无界；本节只需要两者的上述距离有限。把 $x$ 连到最近的 $p\in F$ 再估 $u_G(p)$，得到 $u_G(x)\le u_F(x)+d_{\mathrm H}(F,G)$；交换两者得反向界。反过来在 $F$ 与 $G$ 上分别取上确界，知
$$
\sup_x|u_F(x)-u_G(x)|=d_{\mathrm H}(F,G).
$$
这里比较的是**补集**而不是轮廓之间的距离；新增一个小孔时，孔内也属于新背景。

**定理 17.4（带空间缓冲的厚度稳定性）。** 设 $\Omega,\Lambda$ 都非空、有界、开，且两内距离图的一致差不超过 $\varepsilon\ge0$。对 $t>\varepsilon$，
$$
T_\Omega(t)\ \subseteq\ T_\Lambda(t-\varepsilon)+\overline B(0,\varepsilon),
\qquad
T_\Lambda(t)\ \subseteq\ T_\Omega(t-\varepsilon)+\overline B(0,\varepsilon).
$$

**证明。** 取 $x\in T_\Omega(t)$，选一个覆盖它的闭球，中心 $y$、半径 $s=u_\Omega(y)\ge t$。另一个距离图给 $u_\Lambda(y)\ge s-\varepsilon>0$。若 $|x-y|\le s-\varepsilon$，原位置仍在半径 $s-\varepsilon$ 的同心闭球内，令 $z=x$；否则向 $y$ 移到距离 $s-\varepsilon$ 处，得 $|x-z|\le\varepsilon$。无论哪种情况，$|z-y|\le u_\Lambda(y)$，故 $\tau_\Lambda(z)\ge s-\varepsilon\ge t-\varepsilon$。这证明第一个包含，第二个只要交换图形。

结果没有声称极大球中心本身按同样速度移动，也没说固定半径门槛下的集合总有 Hausdorff 界。即便只把一只圆整体略缩，恰好等于旧半径的门槛也会从留下整圆变成全空。允许半径和空间分别留余量，才适用于不用预先检查临界半径的情况。

## 习题

[查看本章习题解答](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 设 $\Omega=B(a,2)\cup B(b,1)$，且 $|a-b|>3$。求 $\tau_\Omega$ 在两块前景内部的值，写出 $T_\Omega(t)$ 随 $t>0$ 的变化。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 对例题 17.3 的方块，求 $x=(9/10,9/10)$ 的局部厚度。对 $0<t\le1$，另求 $T_\Omega(t)$ 的面积。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 在方块 $\Omega=(-1,1)^2$ 取 $t=1$。求一个严格在原前景内部、属于 $T_\Omega(t)$ 却不在 $\gamma_t(\Omega)$ 中的点，解释两种约定为何不矛盾。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 取 $0<\varepsilon<1/2$、$\Omega=B(0,1)$。先令 $\Lambda=B(0,1-\varepsilon)$，说明不能一般保留定理 17.4 的原半径门槛。再令 $\Lambda=B((\varepsilon,0),1)$，说明即便半径门槛已经放宽，也不能一般删掉空间缓冲。取空间为 $\mathbb R^2$。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 仍取二维单位开圆 $\Omega$，令 $p=(1-\varepsilon,0)$、$\Lambda=\Omega\setminus\{p\}$，其中 $0<\varepsilon<1$。求两距离图的一致差，并证明 $\Lambda$ 有一个极大内圆中心距原来的唯一极大中心为 $1-\varepsilon/2$。

</div>
