# 第三十九章　旋转方向变了，为什么频率不变的波也能不同

想在南北半球各量一次浅水扰动，只读频率，还是同时读东西流速、南北流速和水面高度的相位？如果波长和 Coriolis 参数的绝对值相同，频谱仪分不出这两次测量；在很长波长处，流速矢量转动的方向却正好相反。前两章解释了赤道附近怎样困住波，本章先回到 Coriolis 参数固定的整平面，把「频率一样、极化不同」变成一个可计算的问题。我们会沿着波数空间里的小圈比较相位，从三阶矩阵直接求出 Berry 曲率，并说明为什么把这个曲率在整张平面上积成整数，还不足以得到一个紧化空间上的拓扑不变量。

## 39.1　同一个频谱，三种不同的振幅关系

令 $x$ 向东，$y$ 向北，以归一化重力波速 $1$ 和常值 Coriolis 参数 $f$ 写线性旋转浅水方程：
$$
 u_t-fv=-\phi_x,\qquad
 v_t+fu=-\phi_y,\qquad
 \phi_t+u_x+v_y=0.
 \tag{39.1}
$$
$x,y$ 两个方向均无边界，速度和高度已缩放到相同的能量权重。取复振幅
$X=(U,V,\Phi)^T$，依赖于 $e^{i(k_xx+k_yy-\omega t)}$。物理场是它的实部。乘 $i$ 并整理得到
$$
 H X=\omega X,\qquad
 H(\boldsymbol k,f)=
 \begin{pmatrix}
 0&if&k_x\\-if&0&k_y\\ k_x&k_y&0
 \end{pmatrix}.
 \tag{39.2}
$$
$H$ 是 Hermite 矩阵；振幅的能量内积取 $\langle X,Y\rangle=X^*Y$。对 $S=\operatorname{diag}(1,1,i)$，
$$
 SHS^*=i[\boldsymbol d]_\times,\qquad
 \boldsymbol d=(k_y,-k_x,-f),\qquad
 [\boldsymbol d]_\times z=\boldsymbol d\times z.
 \tag{39.3}
$$
常矩阵 $S$ 是酉的，换这组坐标不改变能量、极化线间的夹角，也不改变下面的曲率。

**命题 39.1（频率和极化线）。** 当 $\boldsymbol d\neq0$ 时，三个简单频率是
$\omega_m=m|\boldsymbol d|$，其中 $m=0,\pm1$。零频线由单位实向量 $n=\boldsymbol d/|\boldsymbol d|$ 张成。取任意满足 $e_1\times e_2=n$ 的实正交单位切向标架，则波带 $m=\pm1$ 的复极化线由
$$
 w_m=\frac{e_1+i m e_2}{\sqrt2}
 \tag{39.4}
$$
张成。

**证明。** 叉乘在 $n$ 方向上为零，并满足 $n\times e_1=e_2$、$n\times e_2=-e_1$。把 (39.4) 代入 $i[n]_\times$，得到本征值 $m$；三个正交方向刚好构成复三维空间的完整基。乘回 $|\boldsymbol d|$ 即得三个频率。$\square$

静止支是地转平衡，非零两支称为惯性重力（Poincaré）波。$f$ 换号不改变 $\sqrt{|\boldsymbol k|^2+f^2}$，但在 $\boldsymbol k=0,\ f\neq0$ 处，非零频率的高度为零，两个速度分量满足 $V=-i m\,\operatorname{sgn}(f)U$；同一频带的旋向翻转。带标号 $m$ 始终指频率正、负或零，不随 $f$ 改名。

## 39.2　换标架能改相位，却改不了曲率

在参数空间的一块小区域上取一个光滑单位振幅 $w$。定义 Berry 联络与曲率
$$
 \mathcal A=i\langle w,dw\rangle,\qquad \mathcal F=d\mathcal A.
 \tag{39.5}
$$
这里公式里的 $d$ 是参数空间外微分，不是 (39.3) 的向量 $\boldsymbol d$。归一化给 $\operatorname{Re}\langle w,dw\rangle=0$，所以联络为实一形式。改变约定 $w\mapsto e^{i\chi}w$ 使 $\mathcal A\mapsto\mathcal A-d\chi$，故 $\mathcal F$ 不变。对于能用一个光滑标架覆盖的小盘，边界联络积分等于盘内曲率积分；选取另一相位，闭路相位至多改变 $2\pi$ 的整数倍。

**定理 39.2（波带曲率是方向曲率的拉回）。** 对波带 $m=\pm1$，若参数为有序的 $(p,q)$ 且 $\boldsymbol d(p,q)\neq0$，则
$$
 \mathcal F_{m,pq}
 =-m\,\frac{\boldsymbol d\cdot(\partial_p\boldsymbol d\times\partial_q\boldsymbol d)}
 {|\boldsymbol d|^3}.
 \tag{39.6}
$$
零频带曲率为零。

**证明。** 让 $(\theta,\varphi)$ 为 $n$ 的球坐标，$e_\theta,e_\varphi$ 按 $e_\theta\times e_\varphi=n$ 定向。由 $e_\varphi\cdot\partial_\varphi e_\theta=\cos\theta$ 和 $e_\theta\cdot\partial_\varphi e_\varphi=-\cos\theta$，
$$
 i\langle w_m,dw_m\rangle=m\cos\theta\,d\varphi,\qquad
 d\mathcal A_m=-m\sin\theta\,d\theta\wedge d\varphi.
$$
球面面积形式作用于 $(\partial_p n,\partial_q n)$ 的值是 $n\cdot(\partial_p n\times\partial_q n)$。对 $n=\boldsymbol d/|\boldsymbol d|$ 微分后，含 $\boldsymbol d$ 自身的平行项在三重积中消掉，留下 (39.6)。球坐标在两极失效，但右端在那里仍光滑，等式延伸成立。对零频带可以直接用全域的实单位 $n$，$n^Tdn=0$，所以曲率为零。$\square$

符号与定义有关：本书用 $i\langle w,dw\rangle$ 和 $dk_x\wedge dk_y$。例如调换东西、南北两轴的顺序会反转曲率分量；比较积分时也要分清取向，不能拿不注明取向的符号比较不同计算。

## 39.3　平面曲率的整数，与三参数空间的电荷

固定 $f\neq0$。从 (39.3)，$\partial_{k_x}\boldsymbol d\times\partial_{k_y}\boldsymbol d=(0,0,1)$，所以
$$
 \mathcal F_m=\frac{m f}{(r^2+f^2)^{3/2}}\,dk_x\wedge dk_y,
 \qquad r=|\boldsymbol k|.
 \tag{39.7}
$$
把半径 $R$ 的圆盘曲率积分除以 $2\pi$，写作 $\mathscr C_m(R)$。极坐标给
$$
 \mathscr C_m(R)=m\left(\operatorname{sgn}(f)-\frac{f}{\sqrt{R^2+f^2}}\right).
 \tag{39.8}
$$
它从零趋向 $m\operatorname{sgn}(f)$，恰好是整数。可是沿 $(R,0)$ 走向无穷，$n$ 趋于 $(0,-1,0)$；沿 $(0,R)$ 则趋于 $(1,0,0)$。不是换个相位就能消除这一区别。将 $Q=i[n]_\times$ 代入谱投影
$$
 P_m=\frac{Q^2+mQ}{2}\quad(m=\pm1),\qquad P_0=I-Q^2=nn^T,
 \tag{39.9}
$$
有 $(P_m)_{11}=(1-n_1^2)/2$，在这两条射线上各趋于 $1/2$ 和 $0$。无穷远没有同一个极化线，因此不能把 (39.8) 的全平面极限直接称为一点紧化后所得的 Chern 数。

不过有一个真正闭合的参数曲面。让 $f$ 也作为参数变动，取 $(k_x,k_y,f)$ 空间中围住原点的球面，以外法向定向。频率只在原点三重相交；球面上各带都简单。$\boldsymbol d=(k_y,-k_x,-f)$ 在这个参数空间是行列式 $-1$ 的等距变换，方向映射反转球面取向。因此，球面上的波带曲率除以 $2\pi$ 的积分为 $2m$，零频带仍为零。它也等于同一带的两个固定 $f$ 平面（$f$ 分别取正和负）全平面通量之差。等价的是这两个积分的差，不是某个单独平面已经在无穷远闭合。

[Delplace、Marston 与 Venaille（2017）](https://doi.org/10.1126/science.aan8819)以这种绕开频带交点的观点说明赤道 Kelvin 与 Yanai 波的存在。第 37–38 章是直接求赤道波的频率；本章只计算均匀参数空间的极化与曲率。下一章会让平面的高波数端也有一个确定极限，再问真正的平面紧化不变量是什么。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1　零频真的满足原方程。** 对 $f\neq0$，从 (39.2) 直接求零频线；用指定的水面振幅 $\Phi$ 表示 $U,V$，核对速度散度为零，并与 $S^*n$ 比较。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2　两边转向为何相反。** 在 $\boldsymbol k=0$、$m=+1$ 时令 $U=1$，分别写出 $f>0$ 和 $f<0$ 的物理速度 $(u(t),v(t))$。从 $t=0$ 的速度和导数判断旋向，解释只测频率为何无法辨认 $f$ 的符号。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3　不要把北极的标架奇点当成曲率。** 在 $n$ 的球面上取 $m=\pm1$，沿 $\theta=\theta_0\in(0,\pi)$ 的纬圈行走，方向为 $\varphi$ 增加。用球坐标的标架算联络积分；再对以北极为中心的球冠算曲率积分。二者为什么只相差 $2\pi$ 的整数倍？

</div>

<div data-mb-exercise="ch39-ex04">

**39.4　半数曲率落在哪个波数范围。** 直接从 (39.7) 积分，求固定 $f\neq0$ 的非零带达到全平面有符号曲率通量的一半时的圆盘半径。检验 $f\mapsto-f$ 对半径和通量的不同影响。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5　没有方向极限，和包住一个交点，不是一回事。** 用 (39.9) 的 $P_0$ 和 $P_m$ 分别检验至少两条射线上的极限不同。再独立计算 $(k_x,k_y,f)$ 空间中、围住原点的球面上的曲率积分，说明为什么该结论不依赖球面半径。

</div>

[查看习题解答](SOLUTIONS.md#第三十九章)
