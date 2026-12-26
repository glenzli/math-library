# 第一章　无源球壳、总磁通与偶极场

在两个同心球面之间，有一片区域既没有体电流，也没有磁荷。区域内的磁场因此无旋且无散。可是，如果只在这片球壳里检查散度，一个穿过每个同心球面的恒定总磁通仍可能漏过检查。球壳不含中心，散度定理能连接两个球面的通量，却不能直接把任一球面缩到中心。

将这个区别写清楚以后，磁标势的常数自由度、单极型数学解和零通量偶极场就有了各自的位置。本章的球面半径和磁场强度都是抽象量。

## 1.1 从局部无旋得到全壳磁标势

固定 $0<a<b<\infty$，取开球壳 $\Omega=\{x\in\mathbb R^3:a<|x|<b\}$。令 $r=|x|$，$\omega=x/r\in\mathbb S^2$，其中 $\mathbb S^2$ 是单位球面。设实向量场 $\mathbf B\in C^1(\Omega;\mathbb R^3)$ 满足
$$
\nabla\times\mathbf B=0,\qquad \nabla\cdot\mathbf B=0.
$$
这是全书的静态无源介质模型，磁导率视为常数。局部的无旋条件可以写成势的形式，要在整个球壳中共同使用一个势，还须核对闭路积分。

**命题 1.1（球壳上的磁标势）。** 在上述条件下，有 $\Phi\in C^2(\Omega;\mathbb R)$ 使 $\mathbf B=-\nabla\Phi$，且 $\Delta\Phi=0$。两个这样的磁标势之差为常数。

**证明。** 取一条分片光滑的闭路 $\gamma$。固定 $r_*\in(a,b)$，沿径向将 $\gamma(s)=r(s)\omega(s)$ 变到 $r_*\omega(s)$，中途的半径可取 $(1-t)r(s)+tr_*$，始终留在壳内。对这个变形的参数面应用 Stokes 公式，两个闭路的积分之差是旋度的曲面积分，值为零。球面上的投影闭路不会覆盖整个球面。具体地，分片光滑曲线在紧的参数区间上有有界速度，可用 $O(N)$ 个半径 $O(1/N)$ 的小球覆盖，所覆盖球面的总面积为 $O(1/N)$。取曲线外一点，从该点作球极投影，把去掉该点的球面送到平面。闭路可在这个平面中用线性插值缩成一点，再拉回球面。对这第二段变形再用 Stokes 公式，闭路积分等于常值闭路的积分零。

固定 $x_*$，令 $\Phi(x)=-\int_{x_*}^x\mathbf B\cdot\mathrm d\ell$，路径在球壳内。由闭路积分为零，这个值与路径选择无关。在 $x$ 附近以短线段改变端点并求导，得到 $\nabla\Phi=-\mathbf B$。因为 $\mathbf B$ 为 $C^1$，故 $\Phi$ 为 $C^2$，且 $\Delta\Phi=-\nabla\cdot\mathbf B=0$。两解之差梯度恒为零，球壳连通，故差为常数。$\square$

## 1.2 壳内无散只能比较两个球面

令 $S_r=\{x:|x|=r\}$。定义径向分量 $B_r(r,\omega)=\mathbf B(r\omega)\cdot\omega$，总磁通
$$
\mathcal F(r)=\int_{S_r}\mathbf B\cdot\omega\,\mathrm dS
=r^2\int_{\mathbb S^2}B_r(r,\omega)\,\mathrm d\omega.
$$
这里 $\mathrm d\omega$ 是单位球面的面积元。对 $a<r_1<r_2<b$ 间的闭子壳取散度积分。外球对该子壳的外法向是 $+\omega$，内球则是 $-\omega$，故 $\mathcal F(r_2)-\mathcal F(r_1)=0$。这说明通量与半径无关。

考察 $\Phi=c/r$，其中 $c$ 为实常数。球壳内 $\Delta(1/r)=0$，所以它给出同样无旋、无散的场 $\mathbf B=c\omega/r^2$。但 $\mathcal F(r)=4\pi c$。这个单极型是球壳内方程的一种数学解，势在中心有奇点。若磁场可以延伸成整个所围球内的光滑无散场，散度定理才会另外给出 $\mathcal F(r)=0$。不需要假定来延伸的区域也无旋。下文将**每个同心球面的总磁通为零**作为额外的建模条件，等价于
$$
\int_{\mathbb S^2} B_r(r,\omega)\,\mathrm d\omega=0
$$
在壳内任一半径成立。

## 1.3 偶极势的径向和切向分量

取常向量 $m\in\mathbb R^3$，定义理想偶极势
$$
\Phi(x)=\frac{m\cdot x}{r^3}=\frac{m\cdot\omega}{r^2}.
$$
因为 $\Phi=-(m\cdot\nabla)(1/r)$，常系数导数与 Laplace 算子可交换，故 $\Phi$ 在球壳内调和。对第一种表达式求梯度得
$$
\mathbf B(r,\omega)=\frac{3(m\cdot\omega)\omega-m}{r^3},
\qquad
B_r(r,\omega)=\frac{2(m\cdot\omega)}{r^3},
\qquad
\mathbf B_{\mathrm{tan}}(r,\omega)=-\frac{m-(m\cdot\omega)\omega}{r^3}.
$$
这里 $\mathbf B_{\mathrm{tan}}=\mathbf B-B_r\omega$。径向分量关于 $\omega\mapsto-\omega$ 是奇函数，单位球面面积在此变换下保持不变，故偶极场的总磁通为零。

例如取 $m=M\mathbf e_3$，$M>0$，用余纬 $\theta$ 表示 $\omega$ 与 $\mathbf e_3$ 的夹角。赤道上 $B_r=0$，但切向场为 $-M\mathbf e_3/r^3$，因此只看径向分量无法在该点读出整个场。在北端轴向 $\omega=\mathbf e_3$，$B_r=2M/r^3$，切向分量为零。沿任一固定方向把半径加倍，场的每个笛卡尔分量都乘以 $1/8$。不同角度给出不同方向关系，径向衰减的指数却相同。这个例子属于下一章的次数一的内部势型。

## 练习

<div data-mb-exercise="geomagnetic-uniform-field">

**练习 1.1.** 取常向量场 $\mathbf B=c\mathbf e_3$，其中 $c\in\mathbb R$。求一个磁标势、球面径向分量和切向分量，并计算总磁通。

</div>

<div data-mb-exercise="geomagnetic-radial-flux-mode">

**练习 1.2.** 设球壳内的场为 $\mathbf B=f(r)\omega$，其中 $f$ 连续可微。推导无散条件对 $f$ 的约束。若在某个半径上总磁通为 $Q$，写出整个球壳的 $f$ 和磁标势。再判断 $Q$ 在场可延伸成整个球内的光滑无散场时能取何值。

</div>

<div data-mb-exercise="geomagnetic-dipole-axes">

**练习 1.3.** 取 $m=\mathbf e_1$。分别求 $x=2\mathbf e_1$ 与 $x=2\mathbf e_3$ 处的偶极场和径向分量。若改在同方向的半径 $4$ 处测量，各场向量怎样变化？假设球壳包含这两个半径。

</div>

<div data-mb-exercise="geomagnetic-shell-boundary-orientation">

**练习 1.4.** 在半径 $1$ 与 $2$ 之间的球壳上，令两边界的径向分量按远离球心的方向计，分别恒为 $2$ 与 $1/2$。检验这些数据是否满足壳内散度定理的通量相容条件，并构造一个满足它们的无旋无散场。若另外要求零总磁通，是否还能用同样的边界数据？

</div>

<div data-mb-exercise="geomagnetic-dipole-shell-energy">

**练习 1.5.** 对第 1.3 节的偶极场，求归一化壳内场能 $\tfrac12\int_{a<|x|<b}|\mathbf B|^2\,\mathrm dx$。可先用球面对称性证明 $\int_{\mathbb S^2}(m\cdot\omega)^2\,\mathrm d\omega=4\pi|m|^2/3$。

</div>
