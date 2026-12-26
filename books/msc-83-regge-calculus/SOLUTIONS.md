# 习题解答

本文各题都用内二面角，角度以弧度计。边亏角为实数；只有把它换成回转矩阵时才按 $2\pi$ 识别。

## 第一章

<div data-mb-solution="projected-dihedral-coordinate-example-answer" data-mb-for="projected-dihedral-coordinate-example">

**1.1** 边 $AB$ 的单位向量是 $(0,0,1)$。投去轴向成分后，$q_C=(1,0,0)$、$q_D=(1,\sqrt3,0)$。因此 $q_C\cdot q_D=1$，两向量的长度为 $1,2$，内角为 $\arccos(1/2)=\pi/3$。沿 $AB$ 滑动只改变两个点的第三坐标，两投影保持原样。它们始终线性独立，因此四面体也没有退化。

</div>

<div data-mb-solution="regular-tetrahedron-interior-angle-answer" data-mb-for="regular-tetrahedron-interior-angle">

**1.2** 设边长为 $a$。$C,D$ 在 $AB$ 上的投影都是中点，因为它们各自到 $A,B$ 等距。垂直分量 $q_C,q_D$ 都长 $\sqrt3 a/2$，且 $|q_C-q_D|=|C-D|=a$。所以

$$
q_C\cdot q_D=\frac{3a^2/4+3a^2/4-a^2}{2}=\frac{a^2}{4},
\qquad
\cos\theta=\frac{a^2/4}{3a^2/4}=\frac13 .
$$

因为 $1/3<1/2=\cos(\pi/3)$，所以 $\theta>\pi/3$。六个这样的角相加超过 $2\pi$，亏角为负。

</div>

<div data-mb-solution="cone-length-detects-missing-turn-answer" data-mb-for="cone-length-detects-missing-turn">

**1.3** 两个亏角分别是 $\pi$ 和 $-\pi$，因而对同向截面都给出旋转 $R_\pi$。而定距圈是各块中的半径 $r$ 圆弧的串联，长度分别是 $\pi r$ 和 $3\pi r$。用圈长与半径的比可以读出实际总角，回转本身不能区分这两种情况。

</div>

<div data-mb-solution="edge-loop-reversal-and-axis-answer" data-mb-for="edge-loop-reversal-and-axis">

**1.4** $m=3$ 时 $\Theta_e=3\pi/2$，$\delta_e=\pi/2$。正绕的法平面回转把 $b_1$ 送到 $b_2$；反绕作逆旋转，把 $b_1$ 送到 $-b_2$。轴向分量都保持 $a$，所以两个结果为 $a+b_2$ 与 $a-b_2$。

</div>

<div data-mb-solution="close-a-local-edge-fan-answer" data-mb-for="close-a-local-edge-fan">

**1.5** 记多边形循环为 $C_m$。单纯连接把两因子中的单纯形取并。于是所给组合就是 $[A,B]*C_m=\{B\}*(\{A\}*C_m)$。内层是圆周的锥，因而为闭圆盘，外层是这个圆盘的锥，为三维球。三角面 $ABC_i$ 各出现在两个四面体中；其余面 $AC_iC_{i+1}$、$BC_iC_{i+1}$ 各只出现一次，正是边界面。

在边界的两种三角面中，含 $A$ 的一类边长是 $1,1,\sqrt2$，直角三角形的外接圆半径为 $\sqrt2/2$。含 $B$ 的一类三边均为 $\sqrt2$，外接圆半径为 $\sqrt{2/3}$。对任一个这样的面，把 $O$ 放在过外心的垂线上，高度取 $\sqrt{1-R^2}$，$R$ 为外接圆半径，就获得到该面三个顶点均为 $1$ 的边。两类高度都严格为正，分别是 $1/\sqrt2$ 和 $1/\sqrt3$。各个新增四面体因而合法，且公共面上的边长由标签一致确定。

新增的是边界球面的锥，也是一只三维球。把两只球沿边界识别得到三维球面 $S^3$。新增四面体至多含 $A,B$ 之一，完全没有加入 $AB$ 的循环，所以原亏角保持 $2\pi-m\pi/2$。

</div>

## 第二章

<div data-mb-solution="face-inequalities-gram-counterexample-answer" data-mb-for="face-inequalities-gram-counterexample">

**2.1** 四个三角形的边长都是 $1,1,3/2$，所以三个严格三角不等式在各面都成立。以顶点 $0$ 为原点，

$$
G=\begin{pmatrix}
1&9/8&-1/8\\
9/8&9/4&9/8\\
-1/8&9/8&1
\end{pmatrix}.
$$

对 $x=(1,-1,1)^{\mathsf T}$ 有 $Gx=(-1/4,0,-1/4)^{\mathsf T}$，故 $x^{\mathsf T}Gx=-1/2<0$。Gram 矩阵即使对应退化的欧氏向量组也只能半正定；这里连半正定都不满足。

</div>

<div data-mb-solution="gram-explicit-three-axes-answer" data-mb-for="gram-explicit-three-axes">

**2.2** 对角元为 $1,4,4$。每个非对角元的分子都是两个对角元之和减对应的边长平方，恰为零，所以 $G=\operatorname{diag}(1,4,4)$。可取 $b_1=(1,0,0),b_2=(0,2,0),b_3=(0,0,2)$。列矩阵的行列式绝对值为 $4$，平行六面体的体积即为 $4$，四面体的体积为 $4/6=2/3$。

</div>

<div data-mb-solution="face-conormal-balance-components-answer" data-mb-for="face-conormal-balance-components">

**2.3** 依给定顶点顺序走一圈，三个边向量依次为 $(2,0,0),(-2,1,0),(0,-1,0)$，是从 $n_f$ 一侧看过去的逆时针顺序。把每个边向量右叉乘 $(0,0,1)$，便得到 $(0,-2,0),(1,2,0),(-1,0,0)$。这些向量已经带上了相应边长，和为 $(0,0,0)$。

</div>

<div data-mb-solution="unweighted-dihedral-sum-changes-answer" data-mb-for="unweighted-dihedral-sum-changes">

**2.4** $h=\sqrt3$ 时 $1+2h^2=7$、$\sqrt{1+h^2}=2$。$BC$ 的角速度是 $\sqrt2/7$，$BD,CD$ 各为 $-1/14$，其余三个为零。不带权的角和导数因此为 $(\sqrt2-1)/7\ne0$。带权时 $BC,BD,CD$ 的长度分别是 $\sqrt2,2,2$，给出 $2/7-1/7-1/7=0$。

</div>

<div data-mb-solution="moving-face-conormal-angle-sign-answer" data-mb-for="moving-face-conormal-angle-sign">

**2.5** $f=BCD$ 的外法向为 $n_f(h)=(h,h,1)/\sqrt{1+2h^2}$，与它相邻的面 $g=ABC$ 有常法向 $n_g=(0,0,-1)$。在 $h=1$ 时，$\cos\theta_{BC}=1/\sqrt3$、$\sin\theta_{BC}=\sqrt{2/3}$，所以

$$
m_{fe}=\frac{(0,0,-1)+(1,1,1)/3}{\sqrt{2/3}}
=\frac{(1,1,-2)}{\sqrt6}.
$$

直接求导有 $\dot n_f(1)=(1,1,-2)/(3\sqrt3)$，而 $\dot n_g=0$。由 (2.5) 得 $\dot\theta_{BC}=(1+1+4)/(3\sqrt3\sqrt6)=\sqrt2/3$，正号与底边的扇形随高度增加而张开一致。

</div>

## 第三章

<div data-mb-solution="regular-four-simplex-boundary-rescale-answer" data-mb-for="regular-four-simplex-boundary-rescale">

**3.1** 由 (3.2)，导数是 $\sum_e\delta_e\dot\ell_e$。在等长状态，各边亏角均为 $\delta_0=2\pi-3\arccos(1/3)>0$。三种方向的导数依次是 $\delta_0,10\delta_0,0$。最后一种方向的总长度速度为零，故在该方向上正负两项抵消；第一种方向的非零导数已经排除了全空间驻值。

</div>

<div data-mb-solution="fixed-total-length-stationarity-answer" data-mb-for="fixed-total-length-stationarity">

**3.2** 可行速度空间是 $\sum_e\dot\ell_e=0$ 的超平面。开集性质保证任意这样的速度可沿直线在短时间内实现，且总边长恒定。若约束驻值，对任意两边 $e,f$，取它们的速度为 $1,-1$，其余零，由 (3.2) 得 $\delta_e-\delta_f=0$。反之，若所有亏角为常数 $c$，则在超平面上 $dS_R=c\sum_e d\ell_e=0$。等长四维单纯形边界的共同值是 $\delta_0>0$，所以它确是总边长固定时的驻值点。

</div>

<div data-mb-solution="regge-hessian-dilation-null-answer" data-mb-for="regge-hessian-dilation-null">

**3.3** 对 $s>0$，所有四面体的二面角在 $\ell\mapsto s\ell$ 时不变，所以 $\delta(s\ell)=\delta(\ell)$。由 (3.2)，$\nabla S_R=\delta$，故在 $s=1$ 求导得到

$$
0=\left.\frac{d}{ds}\nabla S_R(s\ell)\right|_{s=1}=H(\ell)\ell .
$$

这个计算只要求梯度沿缩放轨道恒定，允许该常向量有非零分量。

</div>

<div data-mb-solution="surface-versus-three-dimensional-scaling-answer" data-mb-for="surface-versus-three-dimensional-scaling">

**3.4** 二维四面体边界的每个顶点邻接三个正三角形，各贡献 $\pi/3$，于是每个亏角是 $\pi$，总亏角为 $4\pi$。放大一倍，三角形角保持不变，仍为 $4\pi$。在初始边长 $a$ 的四维单纯形边界上，各边的亏角保持 $\delta_0=2\pi-3\arccos(1/3)$，但 $S_R$ 从 $10a\delta_0$ 变成 $20a\delta_0$。

</div>

<div data-mb-solution="flat-torus-body-diagonal-angles-answer" data-mb-for="flat-torus-body-diagonal-angles">

**3.5** 排列 $(1,2,3)$ 的其余顶点是 $C=(1,0,0)$ 和 $D=(1,1,0)$，轴向单位向量为 $(1,1,1)/\sqrt3$。去掉轴向分量得到 $q_C=(2,-1,-1)/3$、$q_D=(1,1,-2)/3$。内积是 $1/3$，两者长度平方均为 $2/3$，故 $\cos\theta=1/2$，即 $\theta=\pi/3$。六个排列由坐标置换互相得到，且都含 $AB$。这条对角边的内点在立方体内部，其他立方体无法贡献角，因而亏角为 $2\pi-6(\pi/3)=0$。

</div>
