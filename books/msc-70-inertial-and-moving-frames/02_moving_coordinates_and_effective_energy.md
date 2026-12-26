# 第二章　坐标在转动，什么能量保持不变

一个小标记沿光滑圆盘掠过。站在原坐标看，它可以在没有合外力时保持匀速；站在随盘转动的坐标中，轨迹却会弯曲。要让新坐标中的方程仍是“质量乘加速度”，必须把坐标本身的运动贡献移到右边。这样做能为每一项加速度指出来源，也能辨别在匀速转动的系里守恒的量是否还是原来那个动能加势能。

## 对移动的轴求导

沿用[第一章](01_free_motion_and_galilean_frames.md)的 $x=a+Rq$。写 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。对 $R^{\mathsf T}R=I_2$ 求导，知 $R^{\mathsf T}\dot R$ 反对称；任意实二阶反对称矩阵都是 $J$ 的倍数。唯一的系数 $\omega(t)$ 定义该坐标系的角速度，于是 $\dot R=R\omega J$。$\omega$ 用弧度每秒度量，视弧度为无量纲。因为 $R$ 二次可微且 $J^2=-I_2$，
$$
\ddot R=R(\dot\omega J-\omega^2 I_2).
$$

**定理 2.1（运动坐标中的牛顿方程）**　设质点质量 $m>0$，轨迹 $x$ 二次可微，合外力 $F$ 满足 $m\ddot x=F$。在此平移、旋转坐标中，
$$
m\ddot q=R^{\mathsf T}F-mR^{\mathsf T}\ddot a
         -2m\omega J\dot q-m\dot\omega Jq+m\omega^2 q.
$$
反之，若 $q$ 满足此式，则 $x=a+Rq$ 满足原牛顿方程。

**证明。** 对 $x=a+Rq$ 连求两次导数，得到
$$
\ddot x=\ddot a+R\ddot q+2\dot R\dot q+\ddot Rq .
$$
用前文的 $\dot R,\ddot R$ 代入，左乘 $R^{\mathsf T}$ 后用 $m\ddot x=F$ 移项。由于 $R$ 可逆，每一步均可逆，故反向成立。

右边除 $R^{\mathsf T}F$ 外，从左到右依次是坐标原点加速、科里奥利项、变速旋转的欧拉项及离心项。它们都以牛顿计量，但来自同一个换坐标恒等式，不是额外施加在质点上的物理相互作用。尤其 $J\dot q$ 与 $\dot q$ 垂直，所以科里奥利项对新坐标中的速度不做功。

当原点固定、$R$ 以常角速度旋转时，在原坐标中静止的点 $x_0$ 被写成 $q=R^{\mathsf T}x_0$。其 $\dot q=-\omega Jq$、$\ddot q=-\omega^2 q$。在公式右侧取 $F=0$，科里奥利加速度为 $-2\omega J(-\omega Jq)=-2\omega^2 q$，与 $+\omega^2q$ 的离心项合成 $-\omega^2 q$，恰与直接求导一致。两项的单独方向不同，不应只凭“离心”名词决定整体加速度。

## 从功率推出旋转系的有效能量

令原点的平移加速度为零。假定外力在旋转坐标的分量为 $R^{\mathsf T}F=-\nabla V(q)$，其中 $V:\mathbb R^2\to\mathbb R$ 为连续可微、在新坐标中不显含时间的势。对时间可能变化的角速度，定义
$$
E_{\mathrm{rot}}(t)
=\frac12m\|\dot q\|^2+V(q)-\frac12m\omega(t)^2\|q\|^2 .
$$
在常速旋转时，$V-\frac12m\omega^2\|q\|^2$ 的负梯度同时给出真实势力与离心项。

**命题 2.2（有效能量的精确变化率）**　在上述假设下，
$$
\frac{dE_{\mathrm{rot}}}{dt}
=-m\dot\omega(Jq)\cdot\dot q
-m\omega\dot\omega\|q\|^2.
$$
因而当 $\omega$ 恒定时，此有效能量守恒。

**证明。** 动能的导数是 $m\dot q\cdot\ddot q$。把定理的加速度式代入，势力功率和 $\nabla V(q)\cdot\dot q$ 抵消；科里奥利项的点积为零。离心功率为 $m\omega^2 q\cdot\dot q$，抵消对离心势取导时的同类项。但求导还会产生 $-m\omega\dot\omega\|q\|^2$，并且欧拉项的功率 $-m\dot\omega(Jq)\cdot\dot q$ 一般不为零，故得公式。角速度恒定使两项均为零。

## 与原坐标的能量相比

若原点取为固定零点，即 $a=0$，记原坐标所算的瞬时总能量及原点角动量为
$$
E_{\mathrm{lab}}=\frac12m\|\dot x\|^2+V(q),\qquad
L=m(x\times\dot x), \qquad
b\times c=b_xc_y-b_yc_x .
$$
这里 $V(q)=V(R^{\mathsf T}x)$ 可能显含时间；不能直接由“有势”宣称 $E_{\mathrm{lab}}$ 守恒。由 $\dot x=R(\dot q+\omega Jq)$ 以及 $R$ 保持点积与二维行列式，
$$
\begin{aligned}
E_{\mathrm{lab}}
&=\frac12m\|\dot q\|^2+m\omega q\times\dot q
  +\frac12m\omega^2\|q\|^2+V(q),\\
L&=m(q\times\dot q)+m\omega\|q\|^2.
\end{aligned}
$$
相减得到 $E_{\mathrm{rot}}=E_{\mathrm{lab}}-\omega L$。这个等式是当时刻的代数恒等式；要使左边守恒，仍须使用上一节的动力学与定速假设。

例如在旋转坐标中有势 $V(q)=k\|q\|^2/2$，$k>0$。若 $\omega$ 恒定，某个非零 $q_0$ 要在这套坐标中保持静止，必须满足 $kq_0=m\omega^2 q_0$，故 $k=m\omega^2$。反之在这一临界关系下，取 $q(t)\equiv q_0$ 会使动方程右侧为零，所以确实为解。它在原坐标中对应半径 $\|q_0\|$ 的匀速圆周运动，并非在空间静止。这一计算只确定哪些常位置可行；稳定性需要检验扰动轨迹，不能仅看静止条件。

## 习题

<div data-mb-exercise="inertial-frame-02-free-acceleration">

**2.1** 原点固定，$\omega=2$ 每秒且恒定。自由质点在某时刻有 $q=(1,0)$ 米、$\dot q=(0,1)$ 米每秒。分别计算其科里奥利加速度、离心加速度与合加速度。

</div>

<div data-mb-exercise="inertial-frame-02-moving-origin">

**2.2** 坐标轴固定为 $R=J$，原点在某时刻的加速度用原轴表示为 $(2,3)$ 米每平方秒。无外力质点在新轴读出什么加速度？为什么不直接写成 $(-2,-3)$？

</div>

<div data-mb-exercise="inertial-frame-02-energy-balance">

**2.3** 原点固定，$V=0$，$m=2$ 千克、$\omega=1$ 每秒。某时刻 $q=(1,0)$ 米、$\dot q=(0,2)$ 米每秒。直接计算 $E_{\mathrm{rot}}$，并用原坐标的 $E_{\mathrm{lab}}-\omega L$ 核对。

</div>

<div data-mb-exercise="inertial-frame-02-quartic-stationary">

**2.4** 原点不加速，角速度恒定。取 $V(q)=\tfrac12k\|q\|^2+\tfrac14\lambda\|q\|^4$，$k,\lambda>0$。判定在哪些参数下存在旋转坐标中的非零常位置解，求全部这类位置到原点的距离。

</div>

<div data-mb-exercise="inertial-frame-02-variable-angular">

**2.5** 固定原点且 $V=0$。某时刻 $m=1$ 千克、$q=(1,0)$ 米、$\dot q=(0,2)$ 米每秒、$\omega=1$ 每秒、$\dot\omega=3$ 每平方秒。计算 $dE_{\mathrm{rot}}/dt$，说明这个非零结果是否代表原坐标中的自由质点损失动能。

</div>
