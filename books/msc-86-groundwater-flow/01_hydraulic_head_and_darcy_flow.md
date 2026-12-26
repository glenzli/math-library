# 第一章　水头、Darcy 通量与饱和守恒

在一根两端都接水的倾斜砂柱中，低处一端的水压可能更高，水却仍从高处流向低处。如果两端的压差恰好能托住这段高度差，水又会静止。用一个量同时记录压力和高程，就能把这两种情形放进同一个流动方程。

判断出流向之后，还可以问每秒有多少水穿过某个截面。若把截面移到同一根柱的另一处，测得的体积流率如何变化，取决于两个截面之间有多少水补进来。这一收支关系也适用于任意形状的控制体。

## 1.1 水头怎样合并压力和高程

在三维区域 $\Omega\subset\mathbb R^3$ 内取向上为正的高程坐标 $z$，以固定水平面为零点。设饱和孔隙内的水密度为常数 $\rho>0$，重力加速度大小为 $g>0$，孔隙水表压为 $p\colon\Omega\to\mathbb R$。忽略动能项，定义水头
$$
h=z+\frac{p}{\rho g}.
$$
高程 $z$ 和压力水头 $p/(\rho g)$ 都以 $\mathrm{m}$ 计。压强以 $\mathrm{Pa}=\mathrm{kg/(m\,s^2)}$ 计，$\rho g$ 的单位为 $\mathrm{Pa/m}$。把高程零点提高 $c$ 米，同时保持表压基准，$h$ 整体减去 $c$，任意两点的水头差及空间梯度保持原值。

这一分解能立即检验静水情形。若在高度区间上的水满足 $\mathrm dp/\mathrm dz=-\rho g$，则
$$
\frac{\mathrm dh}{\mathrm dz}=1+\frac{1}{\rho g}\frac{\mathrm dp}{\mathrm dz}=0.
$$
例如从 $z=0$ 到 $z=2\,\mathrm m$，压力水头从 $5\,\mathrm m$ 降至 $3\,\mathrm m$，整段水头仍为 $5\,\mathrm m$。压力虽随高度下降，沿竖直方向的水头驱动力为零。

## 1.2 Darcy 定律给出哪一种通量

取远大于单个孔隙的平均尺度，把饱和介质视为连续区域。在密度和黏度固定、线性渗流适用的模型中，采用经验本构关系
$$
\mathbf q=-\mathbf K\nabla h.
$$
$\mathbf q\colon\Omega\to\mathbb R^3$ 是 Darcy 通量，也称比流量，单位为 $\mathrm{m/s}$。它以**含固体骨架在内的总截面积**为参照。对带单位法向量 $\mathbf n$ 的截面 $A$，有符号的过水体积流率为 $Q_A=\int_A\mathbf q\cdot\mathbf n\,\mathrm dA$，单位为 $\mathrm{m^3/s}$。在均匀一维截面模型中，若总截面积为 $A_0$、其中参与流动的水面积为 $A_w>0$，则截面平均孔隙水速度为 $Q_A/A_w$。记有效面积分数 $\phi=A_w/A_0$，它等于相应的 Darcy 法向通量除以 $\phi$。

$\mathbf K(\mathbf x)$ 是量纲为 $\mathrm{m/s}$ 的对称正定 $3\times3$ 水力传导率矩阵。若介质在一点各向同性，则 $\mathbf K=K\mathbf I$，其中 $K>0$，$\mathbf I$ 为单位矩阵。水头梯度以米除以米，量纲为一。根据正定性，任意 $\nabla h\ne0$ 的点都满足
$$
\mathbf q\cdot\nabla h=-\nabla h\cdot\mathbf K\nabla h<0.
$$
因此在这样的点，沿通量方向的水头方向导数为负。各向同性时，通量方向正是 $-\nabla h$ 的方向。各向异性时，正定性只约束内积的符号。例如在某点取 $\nabla h=(1,1,0)$、$\mathbf K=\operatorname{diag}(1,2,1)\,\mathrm{m/s}$，则 $\mathbf q=(-1,-2,0)\,\mathrm{m/s}$，与 $(-1,-1,0)$ 不共线。

## 1.3 用闭合曲面检验守恒

在固定骨架、常密度且始终饱和的稳态模型中，记 $s(\mathbf x)$ 为单位总体积内的水源强度，单位为 $\mathrm{m^3/(m^3\,s)}=\mathrm{s^{-1}}$。约定正值表示补给，负值表示移出。取固定控制体 $U$，其闭包包含在 $\Omega$ 内，边界分片光滑。以外法向量 $\mathbf n$ 定义边界的净流出。控制体内的存水量不随时间变化，所以净流出应等于内部净补给
$$
\int_{\partial U}\mathbf q\cdot\mathbf n\,\mathrm dA
=\int_U s\,\mathrm dV.
$$

**命题 1.1（局部守恒）**　设 $\mathbf q$ 在 $\Omega$ 内连续可微，$s$ 连续。上述关系对每个这样的 $U$ 成立，当且仅当 $\nabla\cdot\mathbf q=s$ 在 $\Omega$ 内逐点成立。若 $\mathbf q$ 由 Darcy 定律给定，稳态水头满足
$$
-\nabla\cdot(\mathbf K\nabla h)=s.
$$

**证明。** 若局部等式成立，对 $U$ 积分，再用散度定理，即得净流出等于净补给。反过来，用散度定理把每个控制体的收支式化为 $\int_U(\nabla\cdot\mathbf q-s)\,\mathrm dV=0$。如果连续函数 $\nabla\cdot\mathbf q-s$ 在某内点为正，取一个足够小、闭包仍在区域内的球，其上函数有正下界，积分将为正。若函数在某内点为负，对其相反数作同样的球内积分将得出矛盾。故函数处处为零。最后代入 $\mathbf q=-\mathbf K\nabla h$ 即得水头方程。$\square$

若在一段水流中 $s=0$，每个控制体的总流入和总流出相抵，各处仍可有非零通量。传导率为正标量常数时，局部式是 $-K\Delta h=s$。第 2 章会用控制体来处理 $K$ 在材料界面上跳变的情况。

## 1.4 从倾斜砂柱的端点算出流量

考虑长 $L=5\,\mathrm m$、总截面积 $A_0=0.03\,\mathrm{m^2}$ 的理想一维砂柱。用距入口一端的轴向距离 $x\in[0,L]$ 作坐标。侧壁无通量，截面上的水头均匀，内部无源，传导率为 $K=10^{-4}\,\mathrm{m/s}$。端点 $x=0$ 的高程和压力水头分别为 $3\,\mathrm m$、$7\,\mathrm m$，端点 $x=L$ 的对应值为 $1\,\mathrm m$、$8\,\mathrm m$。两个边界水头因此是 $10\,\mathrm m$、$9\,\mathrm m$。

在柱内，侧壁无通量、面积恒定。对任意两个截面之间的柱段应用守恒，得出轴向通量 $q$ 为常数。由于 $q=-Kh'$，水头为仿射函数，端点数据给出 $h(x)=10\,\mathrm m-x/5$。因此
$$
q=2\times10^{-5}\,\mathrm{m/s},\qquad
Q=A_0q=6\times10^{-7}\,\mathrm{m^3/s}.
$$
正号表示沿 $x$ 增大的方向。低处一端的水压更高，但高程差使水头沿柱轴下降。如果相同截面上 $\phi=0.25$，其孔隙水平均速度为 $q/\phi=8\times10^{-5}\,\mathrm{m/s}$。这两个速度量共享单位，使用的截面积相差四倍。

## 练习

<div data-mb-exercise="head-column-datum">

**练习 1.1.** 竖直水柱满足 $\mathrm dp/\mathrm dz=-\rho g$，在高程 $4\,\mathrm m$ 的点测得表压 $19\,600\,\mathrm{Pa}$。取 $\rho=1000\,\mathrm{kg/m^3}$，$g=9.8\,\mathrm{m/s^2}$。求高程 $1\,\mathrm m$ 处的表压和原零点下的水头，再求把零点提高 $3\,\mathrm m$ 后两点的水头。

</div>

<div data-mb-exercise="head-flow-cross-section">

**练习 1.2.** 一维无源砂柱长 $4\,\mathrm m$，总截面积 $0.10\,\mathrm{m^2}$，其中参与流动的水面积占 $0.2$。侧壁无通量，$K=2\times10^{-4}\,\mathrm{m/s}$，沿轴两端的高程依次为 $2\,\mathrm m$、$4\,\mathrm m$，压力水头依次为 $6\,\mathrm m$、$1\,\mathrm m$。以轴坐标增加方向为正，求 Darcy 通量、体积流率和平均孔隙水速度。

</div>

<div data-mb-exercise="head-tensor-direction">

**练习 1.3.** 水头在某点的梯度为 $(1,-1,0)$，水力传导率为
$$
\mathbf K=10^{-5}
\begin{pmatrix}
3&1&0\\
1&2&0\\
0&0&1
\end{pmatrix}\mathrm{m/s}.
$$
由二次型证其正定，求通量及通量与水头梯度的内积，并判定通量是否与负梯度平行。

</div>

<div data-mb-exercise="head-uniform-source">

**练习 1.4.** 一维饱和柱长 $L>0$，恒定总截面积为 $A_0>0$，侧壁无通量，$K>0$ 为常数，体积源强为常数 $s_0>0$，两端水头均为 $H$。求稳态水头和轴向通量。两端以各自外法向量计算的体积流出率各是多少？

</div>

<div data-mb-exercise="head-net-balance-counterexample">

**练习 1.5.** 一维柱长 $L>0$，截面积 $A_0>0$，侧壁无通量，常数传导率为 $K>0$。取 $h(x)=H+a\cos(2\pi x/L)$，其中 $a>0$ 的单位为米。求端面净流出率，写出这一水头要在每个子柱内都满足守恒时所需的源强。由这个例子判断，仅核对整根柱的净流出是否足以核实无源稳态。

</div>
