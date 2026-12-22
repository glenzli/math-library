# 第六章　孔径的远场为什么是一张 Fourier 图

第三章的近轴射线让同一物点的多条光线汇到一个几何点；第四章的波动模型却告诉我们，横截面很窄的光会逐渐展开。假如光先经过一扇矩形小孔，我们不仅想知道光斑变宽，还想算出旁边哪里会出现暗带。方法不是再补几条边缘光线，而是先把出孔的波幅分解为横向频率，算每个频率在传播中积累的相位。把这些频率加回来，就能分别解释有限距离、远场和薄透镜焦面出现的图案。

## 6.1 傍轴方程在横向频率中变成一阶方程

沿用第四章的标量复包络 $u(\boldsymbol x,z)$、参考载波 $e^{ikz}$ 及时间约定 $e^{-i\omega t}$，其中 $\boldsymbol x=(x,y)\in\mathbb R^2$、$k=2\pi/\lambda$、$\lambda>0$。只研究均匀区域内的傍轴方程 $\Delta_\perp u+2ik u_z=0$；在 $z=0$ 给定出孔包络 $g$，不另外从完整的 Helmholtz 边界问题求 $g$。采用横向 Fourier 变换
$$
\widehat g(\boldsymbol \nu)=\int_{\mathbb R^2}g(\boldsymbol x)
  e^{-2\pi i\boldsymbol \nu\cdot\boldsymbol x}\,d\boldsymbol x.
$$
$\boldsymbol \nu$ 的单位是每单位长度的周期数，不能和波数 $k$ 的单位中的弧度因子混用。

**命题 6.1（自由传播的乘子）。** 对 Schwartz 函数 $g$，从 $z=0$ 传播到 $z$ 的傍轴解记为 $\mathcal U_z g$，则
$$
\widehat{\mathcal U_zg}(\boldsymbol\nu)
=e^{-i\pi\lambda z|\boldsymbol\nu|^2}\widehat g(\boldsymbol\nu).
\tag{6.1}
$$
它定义了一族 $L^2(\mathbb R^2)$ 上的幺正传播算子，满足 $\mathcal U_{z_1}\mathcal U_{z_2}=\mathcal U_{z_1+z_2}$，并且当 $z\to0$ 时 $\mathcal U_zg\to g$ 于 $L^2$。

**证明。** Fourier 变换将 $\Delta_\perp$ 换成 $-4\pi^2|\boldsymbol\nu|^2$。因此 $2ik\,\partial_z\widehat u=4\pi^2|\boldsymbol\nu|^2\widehat u$，解这一阶常系数方程便得到（6.1），且乘子对频率的任意导数是原乘子乘多项式，所以对 Schwartz 初值可逆变换并按经典意义检验方程。由 Plancherel 定理，相同乘子适用于全部 $L^2$ 初值；它的模恒为 $1$，算子逆为 $\mathcal U_{-z}$，乘子的相位相加给出组合律。因为乘子在 $z\to0$ 时逐点趋于 $1$，且 $(2|\widehat g|)^2$ 可积，由支配收敛知传播在零处强连续。在这个无源标量模型中，强度的截面积分 $\int |u|^2$ 不变，传播改变的是它在截面里的分布。

## 6.2 从频率乘子算出 Fresnel 核

**定理 6.2（Fresnel 积分）。** 设 $g\in L^1\cap L^2(\mathbb R^2)$，$z\ne0$。则传播包络有连续的代表
$$
(\mathcal U_zg)(\boldsymbol x)=\frac1{i\lambda z}
  \int_{\mathbb R^2}
  e^{i\pi|\boldsymbol x-\boldsymbol\rho|^2/(\lambda z)}
  g(\boldsymbol\rho)\,d\boldsymbol\rho .
\tag{6.2}
$$
复振幅 $U=e^{ikz}u$ 还带参考载波，而式（6.2）只写包络。这一公式是在傍轴模型内推导的，不是完整标量波方程对任意光孔的精确解。

**证明。** 为计算核，给（6.1）的乘子先乘上 $e^{-\pi\varepsilon|\boldsymbol\nu|^2}$，$\varepsilon>0$。由二维 Gaussian Fourier 积分，逆变换为
$$
K_\varepsilon(\boldsymbol x)=
\frac1{\varepsilon+i\lambda z}
\exp\left[-\frac{\pi |\boldsymbol x|^2}{\varepsilon+i\lambda z}\right].
$$
这个 Gaussian 公式可先对正实参数 $\varepsilon+i\lambda z$ 的实数情形使用一维公式的乘积，再在参数的右半平面延拓；积分对参数解析来自任意紧子集上的 Gaussian 支配。对每个 $\varepsilon>0$，这个核可积，卷积 $K_\varepsilon*g$ 对应带阻尼的乘子。令 $\varepsilon\downarrow0$，由 Plancherel 和支配收敛，卷积在 $L^2$ 中趋于 $\mathcal U_zg$。同时核逐点趋于 $(i\lambda z)^{-1}e^{i\pi|\boldsymbol x|^2/(\lambda z)}$，且模不超过 $1/|\lambda z|$。因为 $g\in L^1$，对每个 $\boldsymbol x$ 可在卷积积分中取极限，得到（6.2）。从 $L^2$ 收敛列可抽取几乎处处收敛的子序列，所以这个逐点极限代表同一个 $L^2$ 元素。连续性再次由有界核及支配收敛给出。这样做没有把模恒定的 Fresnel 核当成可积卷积核来直接使用。

## 6.3 变换的是光孔振幅，不是光孔强度

设出孔包络 $g$ 支撑在 $|\boldsymbol\rho|\le a$，$a>0$，并令 $z>0$。展开式（6.2）的距离平方，并在下游取 $\boldsymbol x=\lambda z\boldsymbol\nu$，剥去外面的已知相位与振幅因子。记
$$
F_z(\boldsymbol\nu)=i\lambda z\,e^{-i\pi\lambda z|\boldsymbol\nu|^2}
   (\mathcal U_zg)(\lambda z\boldsymbol\nu)
=\int e^{-2\pi i\boldsymbol\nu\cdot\boldsymbol\rho}
   e^{i\pi|\boldsymbol\rho|^2/(\lambda z)}g(\boldsymbol\rho)\,d\boldsymbol\rho .
$$
眼下还不是普通的 $\widehat g$，因为孔径坐标上带着一个二次相位。用 $|e^{it}-1|\le|t|$，得到整个频率平面上的绝对误差界
$$
\sup_{\boldsymbol\nu}|F_z(\boldsymbol\nu)-\widehat g(\boldsymbol\nu)|
\le\frac{\pi}{\lambda z}\int|\boldsymbol\rho|^2|g(\boldsymbol\rho)|\,d\boldsymbol\rho
\le\frac{\pi a^2}{\lambda z}\|g\|_1.
\tag{6.3}
$$
因此当 $a^2/(\lambda z)$ 足够小时，**在本傍轴模型中**，可把归一化远场复振幅近似成孔径复振幅的 Fourier 变换。归一化强度的绝对误差可由（6.3）的右边再乘 $2\|g\|_1$ 控制，因为 $|F_z|,|\widehat g|\le\|g\|_1$。这不是远场暗纹附近的相对误差界：分母很小的时候，小绝对误差仍可能大幅改变相对误差。这也不是对大角度完整波场的近似保证。

**例题 6.3（窄边决定宽光斑）。** 对 $L_x,L_y>0$，设矩形孔径内部复振幅为 $1$，外部为零：
$$
g(x,y)=\mathbf1_{[-L_x/2,L_x/2]}(x)\mathbf1_{[-L_y/2,L_y/2]}(y).
$$
定义 $\operatorname{sinc}(t)=\sin(\pi t)/(\pi t)$，在零点取连续值 $1$。两个一维积分相乘给
$$
\widehat g(\nu_x,\nu_y)
=L_xL_y\,\operatorname{sinc}(L_x\nu_x)\operatorname{sinc}(L_y\nu_y).
\tag{6.4}
$$
故 Fraunhofer 模型的强度相对于中心为两个 $\operatorname{sinc}^2$ 的乘积。在水平中线上，中心两侧的第一个零位于 $x=\pm\lambda z/L_x$；孔径水平边长越小，水平中心亮斑越宽。沿竖直方向则由 $L_y$ 给出同类公式。这里算的零点属于 Fraunhofer 主项，有限 $z$ 下式（6.3）并未保证各零点仍完全相消。若照明有相位变化，应将相位写入 $g$ 后再取变换，而不是先求 $|g|^2$ 的变换。

## 6.4 把远场图搬到透镜后焦面

在正焦距 $F$ 的理想傍轴薄透镜模型中，透镜对入射包络乘相位 $e^{-i\pi|\boldsymbol\rho|^2/(\lambda F)}$。这个负号与第三章的斜率关系相符：相位的横向梯度除以 $k$ 给出局部斜率的改变量 $-\boldsymbol\rho/F$。设 $g$ 包含透镜前的孔径及照明，将带透镜相位的包络作为传播初值，然后用（6.2）传播到 $z=F$。积分中的孔径二次相位精确抵消，得到
$$
u(\boldsymbol x,F)=
\frac{e^{i\pi|\boldsymbol x|^2/(\lambda F)}}{i\lambda F}
\widehat g\left(\frac{\boldsymbol x}{\lambda F}\right).
\tag{6.5}
$$
焦面上的这个关系在所取模型内不需要再假定 $F\gg a^2/\lambda$。它与第 6.3 节的自由传播远场得到相同的强度形状，有不同的理由：远场是孔径二次相位可忽略，透镜后焦面是孔径二次相位由元件抵消。对矩形孔径，式（6.4）于是可直接用 $z=F$ 读出焦面暗纹。焦面与远场的两种关系也可参阅 [TU Delft《Scalar Diffraction Optics》课程正文](https://interactivetextbooks.tudelft.nl/tn2421/content/Chap6_Diffraction/DiffractiveOptics_2022_01Clean.html)。我们暂不把出孔波幅传播模型当作完整成像系统，也没有在这里把点扩散的强度卷积用于任意相干物场。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 对给定初值 $g$，在初始平面额外乘 $e^{2\pi i\boldsymbol\nu_0\cdot\boldsymbol x}$。从（6.1）推导完整傍轴传播场怎样平移、增加什么相位；说明强度图如何移动。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 波长为 $0.55\,\mu\mathrm m$，用焦距 $0.10\,\mathrm m$ 的理想薄透镜观察一扇边长 $L_x=2\,\mathrm{mm},L_y=1\,\mathrm{mm}$ 的矩形孔径。求焦面上沿两条中心轴的第一暗纹距离及中心亮斑的零点到零点宽度。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 出孔振幅 $g$ 为半径 $a$ 的圆盘指示函数。直接计算（6.3）的二阶矩项，求使 $\sup_{\boldsymbol\nu}|F_z-\widehat g|\le0.01\|g\|_1$ 的一个充分传播距离。这个结论为何不能说是所有位置的相对误差不超过百分之一？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 取初值 $g(\boldsymbol x)=e^{-\pi|\boldsymbol x|^2/\sigma^2}$，$\sigma>0$。用（6.1）和 Gaussian Fourier 积分求 $\mathcal U_zg$，并把所得宽度参数换成第四章的 $w_0,z_R$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 把同一矩形孔径分别沿水平方向放在 $-b/2,b/2$ 两处，$b>L_x$，各孔振幅为 $1$。求远场的 Fourier 表达式与中心轴上由两孔抵消形成的第一处正距离零点，说明怎样知道它不是单孔包络的零点。若把其中一个孔的复振幅改为 $-1$，中心会发生什么？

</div>
