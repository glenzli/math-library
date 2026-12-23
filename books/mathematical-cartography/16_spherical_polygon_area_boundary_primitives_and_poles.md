# 第十六章　沿球面边界走一圈，怎样把里面的面积读出来

只知道经纬度顶点，不能决定一块球面区域的面积：两点间走平行圈，还是走最短大圆弧，会围出不同的边界。采用面积积分也不能随意把跨过日期线的一小段经差记为接近一整圈。本章从两个面积原函数出发，把边界形状和经度的连续记录分开处理，并说明怎样在区域包含极点时仍算出正确的面积。

## 16.1 两个面积原函数，分别避开一极

在半径 $R$ 的球上，用经度 $\lambda$ 和纬度 $\varphi$，以「先向东、再向北」给出与外法线相容的朝向。记有向面积元为 $\Omega=R^2\cos\varphi\,d\lambda\wedge d\varphi$。正向边界沿着使区域留在左手边的方向。以下假定区域边界简单、分段光滑，不讨论相交边界的代数面积。

**定理 16.1（避开一极的面积公式）。** 定义
$$
\omega_{\mathrm N}=R^2(1-\sin\varphi)\,d\lambda,\qquad
\omega_{\mathrm S}=-R^2(1+\sin\varphi)\,d\lambda .
\tag{16.1}
$$
第一式在除南极外的球面上光滑，第二式在除北极外光滑。两者外微分都为 $\Omega$。若闭区域 $D$ 完全避开南极，则 $|D|=\oint_{\partial D}\omega_{\mathrm N}$；若它避开北极，可用 $\omega_{\mathrm S}$ 代替。

**证明。** 在非极点对（16.1）直接求导，注意 $d\varphi\wedge d\lambda=-d\lambda\wedge d\varphi$。在无量纲空间坐标 $(x,y,z)=(X/R,Y/R,Z/R)$ 下，$d\lambda=(x\,dy-y\,dx)/(x^2+y^2)$，并且 $x^2+y^2=(1-z)(1+z)$。因此
$$
\omega_{\mathrm N}=R^2\frac{x\,dy-y\,dx}{1+z},
\qquad
\omega_{\mathrm S}=-R^2\frac{x\,dy-y\,dx}{1-z}.
$$
这两个分式分别在对应的保留极点处光滑；导数等式也由连续性延续到那里。然后对所选区域用 Stokes 公式，得到正向边界积分等于内部面积。根据坐标图计算时，不需要为整个区域选一张经度展开图；选的是光滑的面积原函数，不是全局单值的经度角。

## 16.2 连续经差怎样反映绕极一周

只要边界不经过极点，沿一条连续曲线总可将经度连续展开。闭曲线的起末值差为 $2\pi w$，其中 $w$ 是整数：取同一个圆周点的两份实参数，它们必相差整圈。这不要求每个点的经度都落在同一个主值区间。于是同一条有向边界上的两个积分之差为
$$
\oint_{\partial D}(\omega_{\mathrm N}-\omega_{\mathrm S})
=2R^2\oint_{\partial D}d\lambda=4\pi R^2 w .
\tag{16.2}
$$
若两个极点都不在区域内，则对同一个正向边界两式都给同一面积，故 $w=0$。若区域包含北极而避开南极，就要用 $\omega_{\mathrm N}$。另一式对原区域不光滑，不能当成它的面积；它给互补区域在相反边界朝向下的结果，二者相差整球面积。跨了经度切缝不等于绕了极点：例如 $170^\circ$ 走到 $-170^\circ$ 可以是向东二十度的一小段，绕数要在沿完整边界连续展开以后才知道。

若曲线在同一张非极经度图内围成区域，因 $\oint d\lambda=0$，公式简化成
$$
|D|=-R^2\oint_{\partial D}\sin\varphi\,d\lambda .
\tag{16.3}
$$
例如纬度函数 $\varphi=f_{\rm low}(\lambda),f_{\rm high}(\lambda)$ 之间的区域，两端以经线相连。下沿向东、上沿向西，故边界积分就是 $R^2\int(\sin f_{\rm high}-\sin f_{\rm low})\,d\lambda$。这也可由面积元先沿纬度积分独立复算。纬线图形只是这个例子的形状，不是公式（16.1）的限制。

## 16.3 大圆边上的积分可以由端点方位算出

令航向角 $A$ 自真北朝东为正。下文只沿不穿越极点的大圆弧，并将 $\lambda,A$ 沿弧连续读出；固定一个角的初始代表后，两点的差不再随整段同加一圈而改变。

**命题 16.2（大圆边的面积贡献）。** 对这样的大圆边 $\gamma$，
$$
\int_\gamma\sin\varphi\,d\lambda=\Delta A,\qquad
\int_\gamma\omega_{\mathrm N}=R^2(\Delta\lambda-\Delta A).
\tag{16.4}
$$

**证明。** 取单位东向与北向
$$
e_{\mathrm E}=(-\sin\lambda,\cos\lambda,0),\qquad
e_{\mathrm N}=(-\sin\varphi\cos\lambda,-\sin\varphi\sin\lambda,\cos\varphi).
$$
对弧长求导，$\langle e_{\mathrm E}',e_{\mathrm N}\rangle=\sin\varphi\,\lambda'$；交换两个向量时该内积反号。单位切向是 $T=\sin A\, e_{\mathrm E}+\cos A\, e_{\mathrm N}$，所以 $T'$ 的切平面分量为
$$
(A'-\sin\varphi\,\lambda')(\cos A\,e_{\mathrm E}-\sin A\,e_{\mathrm N}).
$$
大圆是过球心的平面截面，其单位速切向的导数指向球的法线，切平面分量为零。因此 $A'=\sin\varphi\,\lambda'$，积分得第一式，再代（16.1）即得第二式。这个证明在大圆边达到最高纬、恰朝东西的时刻仍成立，不必除以北向速度。

若 $\gamma$ 为经线段且不经过极点，两个差都为零；若为赤道边，方位不变，北规范下贡献 $R^2\Delta\lambda$。在一般多边形上把边贡献相加时，要使用每条边自身的方位变化，不是简单求和各顶点方向的任意主值。若边是一般曲线而非大圆，仍可积分（16.1），但不能用（16.4）代换。

## 习题

[本章习题解答](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 求纬度 $\varphi_0$ 以北的球冠面积，并对以南的互补区域使用另一个原函数复算。沿同一条向东纬圈比较两原函数的积分差。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 区域从经度 $170^\circ$ 向东宽 $20^\circ$，介于纬度 $-\pi/6$ 与 $\pi/6$ 之间。用展开经度与边界公式算面积，并说明为什么直接减两个主值会给错误的区域。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 北半球内，区域以两条相差 $\gamma\in(0,\pi)$ 的经线和一段赤道围成，两条经线在北极会合。用纬线 $\varphi=\pi/2-\varepsilon$ 截掉尖端，计算再令 $\varepsilon\downarrow0$，求完整区域面积。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 设 $0<\varphi_0<\pi/2$、$0<h<\pi/2$，以经线 $\lambda=\pm h$、赤道与连接两点 $(\pm h,\varphi_0)$ 的较短大圆弧围成区域。求上边界的纬度函数和面积，并和把上边换成平行圈 $\varphi=\varphi_0$ 的面积比较。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 沿上一题的大圆边向东，从切向量求展开的方位角 $A(\lambda)$。不用直接积分纬度，改用（16.4）复算上一题面积。

</div>
