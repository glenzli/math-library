# 第二章　静止流体的声速到了另一惯性系会变成什么

在均匀静止的流体中，只要线性声速为正实数，一个压缩扰动就可沿两条相反的方向传播。若整团流体向右运动，实验室看到的两条传播速度都要重新计算。先在线性化方程里找出共动系的两条特征，再用 Lorentz 变换改写同一个方程，能够看清声速为什么不会简单地与流速相加，也能辨别声速为零时真正发生的退化。

## 2.1　在线性化方程中读出 $p'(e_0)$

沿用[第一章](01_four_velocity_and_perfect_fluid_projection.md)的平直时空、号差与 $c=1$ 单位。限定一维纵向扰动：状态只随 $t,x$ 变，速度只有沿 $x$ 的分量。给定在 $e_0>0$ 附近光滑的状态方程 $p=p(e)$，设 $p_0=p(e_0)$、$w_0=e_0+p_0>0$。在静止均匀背景 $(e,\mathbf v)=(e_0,0)$ 上，取

$$
e=e_0+\epsilon q,\qquad v=\epsilon b,\qquad \chi=p'(e_0).
$$

这里 $q,b$ 是一阶扰动系数，$v$ 为有符号的坐标速度。因为 $\gamma=1+O(\epsilon^2)$，沿流导数的一阶变化来自速度的空间分量。作用于常背景 $e_0$ 时该部分为零，所以 $De=\epsilon q_t+o(\epsilon)$，并且 $\theta=\epsilon b_x+o(\epsilon)$。四加速度的空间分量为 $\epsilon b_t+o(\epsilon)$，压强梯度在共动空间的一阶项为 $\epsilon\chi q_x+o(\epsilon)$。保留 (1.2) 的一阶项，得到

$$
q_t+w_0 b_x=0,\qquad w_0 b_t+\chi q_x=0 .
\tag{2.1}
$$

这些方程求的是无穷小扰动的传播。系数 $w_0$ 非零，因此可将它们写为 $U_t+A_0U_x=0$，其中 $U=(q,b)^{\mathsf T}$、

$$
A_0=\begin{pmatrix}0&w_0\\ \chi/w_0&0\end{pmatrix}.
$$

特征多项式是 $\lambda^2-\chi$。当 $\chi>0$，定义共动声速 $c_s=\sqrt{\chi}$，两条特征速度为 $\pm c_s$。从 (2.1) 可直接核对

$$
R_\pm=q\pm(w_0/c_s)b,\qquad
(\partial_t\pm c_s\partial_x)R_\pm=0 .
\tag{2.2}
$$

这两个组合线性独立，沿各自的直线特征保持常值。若 $\chi=0$，第二式变成 $b_t=0$。对光滑初值 $q_0(x),b_0(x)$，解为 $b(t,x)=b_0(x)$、$q(t,x)=q_0(x)-w_0t\,b_0'(x)$。此时 $A_0$ 有重特征值零，但只有一个独立特征方向的特征向量，两个变量没有解耦。若 $\chi<0$，矩阵没有实特征速度，消去 $b$ 所得的 $q_{tt}-\chi q_{xx}=0$ 对非零波数有随时间指数增长的 Fourier 模式。

## 2.2　把特征方向从共动系变到实验室

**定理 2.1（均匀背景的一维声速变换）。** 在实验室坐标 $(t,x)$ 中，令背景流速为常数 $v_\ast\in(-1,1)$。若 $0<c_s\le1$，两条纵向声学特征的坐标速度为

$$
\lambda_\pm=\frac{v_\ast\pm c_s}{1\pm v_\ast c_s}.
\tag{2.3}
$$

两者不同且 $|\lambda_\pm|\le1$，等号仅在 $c_s=1$ 时成立。若 $c_s=0$，唯一的重复速度为 $v_\ast$，零声速时的一阶系统仍不具有两个独立特征变量。

**证明。** 在共动惯性坐标 $(t',x')$ 中，背景为静止，(2.1) 成立。因为原能动量方程是张量散度等于零，而 $e,p$ 是标量，常 Lorentz 变换保持方程及状态关系，也与对光滑扰动族取一阶系数交换。令 $\gamma_\ast=(1-v_\ast^2)^{-1/2}$，则

$$
t'=\gamma_\ast(t-v_\ast x),\qquad
x'=\gamma_\ast(x-v_\ast t).
$$

从逆变换可得 $\partial_{t'}=\gamma_\ast(\partial_t+v_\ast\partial_x)$、$\partial_{x'}=\gamma_\ast(v_\ast\partial_t+\partial_x)$。将 (2.2) 用这两个导数改写，得到

$$
(1\pm v_\ast c_s)\partial_t R_\pm
+(v_\ast\pm c_s)\partial_xR_\pm=0.
$$

当 $0<c_s\le1$，两个时间系数均为正。除以时间系数得到 (2.3)，而

$$
1-\lambda_\pm^2
=\frac{(1-v_\ast^2)(1-c_s^2)}{(1\pm v_\ast c_s)^2},\qquad
\lambda_+-\lambda_-=\frac{2c_s(1-v_\ast^2)}{1-v_\ast^2c_s^2}>0 .
$$

这给出因果速度的界与互异性。若 $c_s=0$，变换后的主矩阵为 $(I+v_\ast A_0)^{-1}(v_\ast I+A_0)$。因 $A_0^2=0$ 且 $A_0\ne0$，它等于 $v_\ast I+(1-v_\ast^2)A_0$。所以仍是一个带非零幂零部分的重根，速度为 $v_\ast$。$\square$

例如取 $v_\ast=3/5,c_s=1/2$。两条特征速度依次为 $11/13$ 与 $1/7$。虽然共动系有一条声音向左传播，在实验室里两条特征都向右。对照 [Martí 与 Müller，第 9.2 节的特征速度公式](https://pmc.ncbi.nlm.nih.gov/articles/PMC5256088/)，这里仅使用与流速共线的一维扰动。

## 2.3　压强的大小并不决定因果声速

若只给出 $e>0$、$0\le p\le e$，状态方程的导数仍可超过 $1$。例如在 $0.9<e<1.1$ 的合成模型中取

$$
p(e)=\frac12+2(e-1).
$$

这个区间内 $0.3<p<0.7<e$，且 $w>0$。但在 $e_0=1$ 处，(2.1) 的 $\chi=2$，给出共动速度 $\pm\sqrt2$，超过模型中的光速 $1$。因此要让线性声学特征落在光锥内，需要检查状态方程的导数，而除了导数以外，张量能流的代数性质还有自己的条件。

对共动速度 $s=\pm c_s$，Lorentz 变换本身仍将这个方向的时间分量乘上 $\gamma_\ast(1+v_\ast s)$。若 $c_s>1$，可能选到一个惯性系令该因子为零；这时该方向在那个时间坐标中无有限的速度斜率。[第三章](03_conservation_energy_conditions_and_primitive_recovery.md) 将把能流的因果性质和守恒变量的可恢复性放到同一个代数框架中。

## 习题

<div data-mb-exercise="linear-wave-equation-in-rest-frame">

**2.1　从两个一阶式得到波动方程。** 从 (2.1) 消去 $b$，求关于 $q$ 的二阶方程。若初始扰动为 $q(0,x)=q_0(x)$、$b(0,x)=b_0(x)$，给出这条二阶方程中的初始时间导数。

</div>

<div data-mb-exercise="direction-of-left-acoustic-characteristic">

**2.2　哪一侧的波会随流一起向右？** 取 $v_\ast=1/2,c_s=1/3$，求两条实验室特征速度。对一般 $0<c_s\le1$ 与 $|v_\ast|<1$，给出实验室左族速度为正、零、负的条件。

</div>

<div data-mb-exercise="zero-sound-speed-jordan-mode">

**2.3　零声速的初值响应。** 在静止背景取 $\chi=0$，$q_0=0$、$b_0(x)=A\sin(kx)$，其中 $A\ne0$、$k>0$。求 $q,b$，指出为何把两条重合特征当作两个互不耦合的静止波会得到不同结果。

</div>

<div data-mb-exercise="negative-pressure-derivative-growing-mode">

**2.4　构造一个指数增长的模式。** 设 $\chi=-1/2$ 且 $w_0>0$。对 $k>0$，取 $q=e^{\omega t}\cos(kx)$，求 $\omega>0$ 和使 (2.1) 成立的 $b(t,x)$。

</div>

<div data-mb-exercise="lightlike-and-spacelike-sound-directions">

**2.5　光速边界和超光速方向的比较。** 若 $c_s=1$，由 (2.3) 求任意惯性系中的两条特征。若 $c_s=\sqrt2$，给出一个背景速度 $v_\ast$，使共动系右行特征在实验室坐标中没有有限的速度斜率。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
