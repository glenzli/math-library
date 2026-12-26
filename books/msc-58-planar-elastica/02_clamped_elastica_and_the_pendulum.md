# 第二章　夹住端点之后的变分问题

把细杆的两端夹在固定位置，并让夹具各自锁住端点的切线方向。改变杆中间一小段的角度，端点方向可以保持，端点位置却可能跟着变。于是任意的小扰动并不能直接用于比较能量。需要先证明最低能量有一条可行的曲线实现，再找出一种小扰动，让位移条件保持成立而仍有足够自由度来计算一阶变化。

## 2.1 把夹持条件写成两个积分

沿用[第一章](01_tangent_angle_and_bending_energy.md)的弧长参数 $s\in[0,L]$、切向量 $T_\theta=(\cos\theta,\sin\theta)$ 与能量

$$
E(\theta)=\frac12\int_0^L|\theta'(s)|^2\,ds.
$$

固定初始位置 $p$，终点位移 $D\in\mathbb R^2$，并选定实数端点角度 $\alpha,\beta$。夹持条件给出首尾切线所在方向；固定实数角度还选定了整圈转动的分支。角度的**可行集** $\mathcal A$ 由下列函数组成：

$$
\theta(s)=\alpha+\int_0^s v(u)\,du,\quad
v\in L^2(0,L),\qquad
\theta(L)=\beta,\qquad
G(\theta)=\int_0^L T_\theta(s)\,ds=D.
$$

这里 $G$ 的两个实坐标分别是水平和竖直位移。若 $\theta\in\mathcal A$，重建公式给出满足这些条件的单位速度曲线；对本章问题，只要求这份曲线服从所列夹持约束，允许自交。

$|D|\le L$ 是必要条件。由命题 1.2，若 $|D|=L$，可行曲线只能是一条直线，其方向为 $D/L$，实数角度必须恒定。因此 $\alpha=\beta$ 且这个角的单位向量为 $D/L$ 时，直线恰好可行，否则该等号情形没有可行解。以下的存在性结论直接以 $\mathcal A\ne\varnothing$ 为条件。

## 2.2 能量有界时，极限仍服从夹具

**外部输入（弱收敛子列）。** 在可分 Hilbert 空间内，每个有界列有一个弱收敛子列。本章将它用于实 $L^2(0,L)$。$v_j$ 弱趋于 $v$ 的意思是对每个 $w\in L^2(0,L)$，有 $\int v_jw\to\int vw$。区间上的 $L^2$ 可分，例如有理端点与有理取值的阶梯函数稠密。参见 Richard Melrose，MIT 18.102 讲义第三章第 15 节命题 3.13。[Hilbert Spaces](https://math.mit.edu/~rbm/18-102-S17/Chapter3.pdf#page=19)

**定理 2.1（夹持问题的最小值存在）。** 若 $\mathcal A$ 非空，则 $E$ 在 $\mathcal A$ 上取得最小值。

**证明。** 取一列可行角度 $\theta_j$ 使 $E(\theta_j)$ 趋于下确界。令 $v_j=\theta_j'$。能量界就是 $L^2$ 范数界，故可抽子列使 $v_j$ 弱趋于某个 $v\in L^2(0,L)$。定义 $\theta(s)=\alpha+\int_0^s v(u)\,du$。因为每个区间的示性函数属于 $L^2$，弱收敛给出对每个 $s$ 的逐点收敛 $\theta_j(s)\to\theta(s)$。

这个收敛还是一致的。若所有 $\|v_j\|_2$ 及 $\|v\|_2$ 由 $M$ 控制，Cauchy–Schwarz 给出

$$
|\theta_j(s)-\theta_j(t)|\le M|s-t|^{1/2},
$$

对 $\theta$ 亦成立。给定正误差，先取有限分点，使段长足够小，分点到段内点的角度变化都小于误差的三分之一。再利用有限个分点处的逐点收敛，同时把分点值之差控制到三分之一。三段误差相加，给出一致收敛。

所以 $\theta(L)=\beta$，并且正弦和余弦的一致收敛给出 $G(\theta)=D$。最后由平方展开，

$$
\|v_j\|_2^2=\|v\|_2^2+2\langle v,v_j-v\rangle+\|v_j-v\|_2^2 .
$$

中间项由弱收敛趋于零，末项非负，故 $E(\theta)\le\liminf_j E(\theta_j)$。这个可行的 $\theta$ 因而达到最小值。

例如取 $\alpha=0,\beta=\pi$ 与 $D=(0,2L/\pi)$。令 $\theta(s)=\pi s/L$，积分确给出这个位移，重建的是半圆。对任意满足这两个端点角的函数，$\int_0^L\theta'=\pi$，故能量至少为 $\pi^2/(2L)$，等号要求 $\theta'$ 常值。这个半圆实现了下界，且在所定实数端点角的可行集中唯一。

## 2.3 两个位移限制怎样出现为两个乘子

记 $\mathcal H_0$ 为绝对连续、两端为零且导数属于 $L^2(0,L)$ 的实值函数空间。$\theta+h$（$h\in\mathcal H_0$）保留端点角。对这种扰动，一阶位移与能量变化分别为

$$
B_\theta h=\int_0^L N_\theta(s)h(s)\,ds,\qquad
\mathcal E_\theta h=\int_0^L\theta'(s)h'(s)\,ds,\qquad
N_\theta=(-\sin\theta,\cos\theta).
$$

这来自对 $G(\theta+\varepsilon h)$ 和 $E(\theta+\varepsilon h)$ 求导。对 $G$，正弦余弦的一阶余项受 $\varepsilon^2\|h\|_\infty^2$ 的常数倍控制。对 $E$，直接展开平方得到二阶余项 $\tfrac{\varepsilon^2}{2}\|h'\|_2^2$。

**引理 2.2（非直杆有两种独立的位移变化）。** 若 $\theta$ 非常数，则 $B_\theta:\mathcal H_0\to\mathbb R^2$ 满射。

**证明。** 若像不是全平面，取非零 $\lambda$ 与其正交。于是 $\int_0^L(\lambda\cdot N_\theta)h=0$ 对所有 $h\in\mathcal H_0$ 成立。若连续函数 $\lambda\cdot N_\theta$ 在某个内点非零，它在一个小区间内同号，可取非负、局部支撑且不恒为零的分段线性 $h$，使积分非零。因此 $\lambda\cdot N_\theta$ 在内部全为零，连续性使它在端点也为零。于是 $T_\theta$ 始终平行于 $\lambda$，其值只能在两个相反的单位向量中选择。连续性使 $T_\theta$ 恒定，又使实数角度 $\theta$ 恒定，矛盾。

**外部输入（有限维隐函数定理）。** 对 $C^1$ 映射 $\Phi:\mathbb R\times\mathbb R^2\to\mathbb R^2$，若 $\Phi(0,0)=0$ 且在原点对第二变量的偏导可逆，则原点附近存在 $C^1$ 函数 $a(t)$，使 $a(0)=0$ 且 $\Phi(t,a(t))=0$。下面用它把线性条件 $B_\theta h=0$ 变成一条真实保端点的变分。参见 MIT 18.022 讲义第 1 页。[The implicit function theorem](https://math.mit.edu/~larsh/teaching/F2007/handouts/implicit.pdf)

**定理 2.3（夹持弹性曲线的角度方程）。** 设 $\theta\in\mathcal A$ 是最小值点，且 $\theta$ 非常数。存在唯一的常向量 $\lambda=(\lambda_1,\lambda_2)$ 使 $\theta$ 光滑并满足

$$
\theta''=-\lambda_1\sin\theta+\lambda_2\cos\theta .
$$

**证明。** 由引理 2.2 取 $h_1,h_2\in\mathcal H_0$，使 $B_\theta h_1,B_\theta h_2$ 构成平面的一组基。任取满足 $B_\theta h=0$ 的 $h\in\mathcal H_0$。考察

$$
\Phi(t,a)=G(\theta+t h+a_1h_1+a_2h_2)-D.
$$

这里的有限维映射为 $C^1$，因为 $h,h_1,h_2$ 连续有界，可对积分逐个参数求导，各导函数随参数连续。在原点有 $\Phi(0,0)=0$，且对 $a$ 的偏导两列就是 $B_\theta h_1,B_\theta h_2$。隐函数定理给出 $a(t)$，沿真实变分曲线保持 $G=D$。在 $t=0$ 求导，因 $B_\theta h=0$ 而得到 $a'(0)=0$。角度的端点也一直不变，故由能量极小性得 $\mathcal E_\theta h=0$。

这说明 $\mathcal E_\theta$ 在 $B_\theta$ 的核上为零。因 $B_\theta$ 满射，存在唯一一个 $\lambda$ 使对所有 $\mathcal H_0$ 中的 $h$ 都有

$$
\int_0^L \theta' h'\,ds+\int_0^L(\lambda\cdot N_\theta)h\,ds=0.
$$

确切地说，先在两个已选试探函数上确定 $\lambda\cdot B_\theta h_i=-\mathcal E_\theta h_i$，再从任意 $h$ 减去适当的 $h_1,h_2$ 线性组合，剩下的函数属于核。

令 $w(s)=\int_0^s\lambda\cdot N_\theta(u)\,du$。分部积分并用 $h(0)=h(L)=0$，得到 $\int_0^L(\theta'-w)h'=0$。对任意积分为零的 $q\in L^2$，都可以用 $h(s)=\int_0^s q(u)\,du$ 代入。特别可取 $q=(\theta'-w)-L^{-1}\int_0^L(\theta'-w)$，从而 $\theta'-w$ 几乎处处等于一个常数。再用角度的积分表示，$\theta'$ 有连续代表且导数为 $w'=\lambda\cdot N_\theta$。故 $\theta$ 为 $C^2$，满足所列方程。右侧是角度的光滑函数，逐次求导即知 $\theta$ 光滑。

## 2.4 先找出沿杆不变的读数

将定理 2.3 的方程乘以 $\theta'$。链式法则给出

$$
\frac{d}{ds}\left(\frac12(\theta')^2-\lambda_1\cos\theta-\lambda_2\sin\theta\right)=0.
$$

所以括号内的量沿整条杆恒定。若 $\lambda\ne0$，将角度原点转到 $\lambda$ 的方向，把方程写成 $\phi''=-|\lambda|\sin\phi$，与摆方程同形。这里的独立变量是杆上的弧长 $s$。若 $\lambda=0$，方程给出恒定曲率，非恒定角度时重建为圆弧。给定一组夹持数据时，还需用端点角和两个位移积分确定可行的参数。

这种切向量的变分写法和摆的类比也见于 TU Berlin *Geometry II* 讲义第 4 节 *Elastica*，其中从固定端点位移的切向量积分开始得到相同类型的方程。[Geometry II Lecture Notes](https://page.math.tu-berlin.de/~techter/lecture_notes/geometry2_lecture_notes.pdf#page=28)

## 习题

<div data-mb-exercise="pe02-straight-data">

**练习 2.1。** 取 $D=(L,0)$。判断实数端点角 $\alpha=0,\beta=2\pi$ 时可行集是否非空。再判断 $\alpha=\beta=2\pi$ 时可行角度及最小能量。说明两个问题中端点切向量为何相同。

</div>

<div data-mb-exercise="pe02-symmetric-arc">

**练习 2.2。** 固定 $0<\alpha<\pi$，取端点角 $\alpha,-\alpha$ 和位移 $D=(L\sin\alpha/\alpha,0)$。证明 $\theta(s)=\alpha(1-2s/L)$ 可行，并证明它是唯一的能量最小者。

</div>

<div data-mb-exercise="pe02-two-directions">

**练习 2.3。** 取 $\theta(s)=\pi s/(2L)$。在 $(0,L/4)$ 与 $(3L/4,L)$ 各选一个非负、局部支撑而不恒为零的分段线性函数 $h_1,h_2$。用二重积分直接证明 $B_\theta h_1$ 和 $B_\theta h_2$ 的行列式为正。

</div>

<div data-mb-exercise="pe02-pendulum-control">

**练习 2.4。** 对常数 $F>0$ 考察方程 $\theta''=-F\sin\theta$，初值 $\theta(0)=\theta_0\in(0,\pi)$、$\theta'(0)=0$。求第一积分的常数值，证明解在其存在区间内不能达到 $\theta=\pi$ 或 $\theta=-\pi$。利用连续性进一步给出 $|\theta(s)|$ 的上界。

</div>

<div data-mb-exercise="pe02-reflection">

**练习 2.5。** 沿横轴反射平面，把夹持数据 $(\alpha,\beta,D_x,D_y)$ 变成 $(-\alpha,-\beta,D_x,-D_y)$。证明 $\theta\mapsto-\theta$ 给出两个可行集间保持能量的双射。若某个非直线最小者的乘子为 $(\lambda_1,\lambda_2)$，求反射后最小者的乘子。

</div>
