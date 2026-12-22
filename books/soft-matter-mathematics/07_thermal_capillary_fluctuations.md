# 第七章　平液面为什么仍然粗糙

如果没有风也没有外来波，平界面当然是上一章势能最低的形状。但在有限温度下，一个瞬时观察到的界面并不会每处都正好在最低点。较长的起伏和较短的起伏，各自需要不同的能量；温度相同，分给它们的典型高度也不相同。我们从一个有限分辨率的界面做起，算出每个波数的高度方差，再查看把观察面积放大或把分辨率提高时，为什么会遇到两个不同的极限。

## 7.1 一个复系数只代表一对实自由度

取边长 $L$ 的水平周期方形 $[0,L]^2$，从高度上减去空间平均值，固定零波数。沿用 $\gamma>0$ 与 $\kappa\ge0$，势能取第六章的小坡度二次式
$$
\mathcal E[\eta]=\frac12\int_{[0,L]^2}
  (\gamma|\nabla\eta|^2+\kappa\eta^2)\,d\boldsymbol r.
$$
设最高模态指标半径为整数 $N\ge1$，定义
$$
S_N=\{\boldsymbol n\in\mathbb Z^2:0<|\boldsymbol n|\le N\},\qquad
\boldsymbol k_{\boldsymbol n}=2\pi\boldsymbol n/L,\qquad
\eta(\boldsymbol r)=\sum_{\boldsymbol n\in S_N}
 a_{\boldsymbol n}e^{i\boldsymbol k_{\boldsymbol n}\cdot\boldsymbol r},
\qquad a_{-\boldsymbol n}=\overline{a_{\boldsymbol n}}.
$$
实值条件不可少：正负波数不能各自再当成一份独立的复自由度。给每对 $\{\boldsymbol n,-\boldsymbol n\}$ 只留一个代表，得到集合 $S_N^+$。用周期正交性和 $K(k)=\kappa+\gamma k^2$，
$$
\mathcal E[\eta]
=\frac{L^2}{2}\sum_{\boldsymbol n\in S_N}K(|\boldsymbol k_{\boldsymbol n}|)|a_{\boldsymbol n}|^2
=L^2\sum_{\boldsymbol n\in S_N^+}K(|\boldsymbol k_{\boldsymbol n}|)|a_{\boldsymbol n}|^2.
$$

**定义 7.1（有限模态 Gibbs 模型）。** 取温度 $T>0$、Boltzmann 常数 $k_{\mathrm B}$、$\beta=1/(k_{\mathrm B}T)$。在各独立复系数的实部和虚部上取联合概率密度，正比于 $e^{-\beta\mathcal E[\eta]}$，以这些实坐标的 Lebesgue 测度为基准。这是经典平衡模型的假设；它不声称第六章的无黏振动自己会走到热平衡。若另在同一有限模态系统的速度上加入独立的二次动能，积分掉速度只改变归一化常数，不改变高度分布。

**命题 7.2（谱与空间协方差）。** 对独立代表，各 $a_{\boldsymbol n}$ 独立，实部和虚部均值为零、方差均为 $k_{\mathrm B}T/(2L^2K(|\boldsymbol k_{\boldsymbol n}|))$。于是
$$
\begin{aligned}
\mathbb E|a_{\boldsymbol n}|^2&=\frac{k_{\mathrm B}T}{L^2K(|\boldsymbol k_{\boldsymbol n}|)},\\
C_N(\boldsymbol r):=\mathbb E[\eta(\boldsymbol r)\eta(\boldsymbol 0)]
&=\frac{k_{\mathrm B}T}{L^2}
  \sum_{\boldsymbol n\in S_N}
  \frac{\cos(\boldsymbol k_{\boldsymbol n}\cdot\boldsymbol r)}{K(|\boldsymbol k_{\boldsymbol n}|)},\\
\mathbb E[|\eta(\boldsymbol r)-\eta(\boldsymbol 0)|^2]
&=2(C_N(\boldsymbol 0)-C_N(\boldsymbol r)).
\end{aligned}
\tag{7.1}
$$

**证明。** 能量的分项使联合密度分解。一对波数的代表系数 $a=u+iv$ 的密度正比于 $e^{-c(u^2+v^2)}$，其中 $c=\beta L^2K$。两个独立实 Gaussian 的方差都为 $1/(2c)$，故 $\mathbb E a^2=0$、$\mathbb E|a|^2=1/c$。把 Fourier 展开代入空间协方差，只有配对的正负波数乘积非零；同一波数对两项恰好把复指数换为余弦。对任意两点做这一步，协方差也只依赖于两点之差，所以两点方差均为 $C_N(\boldsymbol 0)$，展开高度差平方即得第三式。

因此膜面虽然平均高度为零，典型幅度并不为零。增长波数会提高 $K$，降低每一模式的平均高度平方；但高波数的模式数也在增多。这两个效应必须放在一起算。

## 7.2 无重力时，为什么每一段对数波数都还看得见

**定理 7.3（二维界面的对数粗糙度）。** 若 $\kappa=0$，则
$$
C_N(\boldsymbol 0)=\frac{k_{\mathrm B}T}{4\pi^2\gamma}
  \sum_{0<|\boldsymbol n|\le N}\frac1{|\boldsymbol n|^2}
=\frac{k_{\mathrm B}T}{2\pi\gamma}\log N+O(k_{\mathrm B}T/\gamma)
\qquad(N\to\infty),
\tag{7.2}
$$
其中 $O(k_{\mathrm B}T/\gamma)$ 指余项绝对值由一个与 $N,L$ 无关的数乘 $k_{\mathrm B}T/\gamma$ 控制。

**证明。** 第一式由式（7.1）中 $K=\gamma|\boldsymbol k|^2$ 得到。为算格点和，对 $|\boldsymbol n|\ge2$ 用单位方格 $Q_{\boldsymbol n}=\boldsymbol n+[-1/2,1/2]^2$。因为 $|\nabla(|\boldsymbol r|^{-2})|=2|\boldsymbol r|^{-3}$，方格内的 $|\boldsymbol r|$ 与 $|\boldsymbol n|$ 可用正的固定倍数互相控制，故
$$
\left|\int_{Q_{\boldsymbol n}}|\boldsymbol r|^{-2}\,d\boldsymbol r-|\boldsymbol n|^{-2}\right|
\le C|\boldsymbol n|^{-3}.
$$
每个厚度为 $1$、半径约为整数 $j$ 的环中，格点数为 $O(j)$：围绕这些格点的不交方格落入一个宽度有界、面积为 $O(j)$ 的稍大圆环。于是积分替换的误差总和有界，因为 $\sum_{j\ge2}j^{-2}$ 收敛。方格并集与圆环 $2\le|\boldsymbol r|\le N$ 至多在内外边界相差固定厚度，积分的差仍有界。极坐标给圆环积分 $2\pi\log(N/2)$。补回有限个小格点后即得格点和 $2\pi\log N+O(1)$。

若固定 $L$ 却令 $N\to\infty$，发散来自把非常短的波一直加进去。反过来，若最高物理波数 $\Lambda>0$ 固定，取 $N=\lfloor \Lambda L/(2\pi)\rfloor$，再令 $L\to\infty$，同一个 $\log N$ 公式则说明越大容器允许越长的波，方差按 $\log L$ 增长（$\Lambda$ 固定时的有界项依赖于它）。因此必须说明哪个尺度在变，不能笼统说所有增大的方差都来自短波。

## 7.3 重力切掉长波，却不替你决定分辨率

**命题 7.4（固定最短尺度的大面积极限）。** 设 $\kappa>0$，固定最高物理波数 $\Lambda>0$，仍取 $N=\lfloor\Lambda L/(2\pi)\rfloor$。当 $L\to\infty$，
$$
C_N(\boldsymbol 0)\longrightarrow
\frac{k_{\mathrm B}T}{4\pi\gamma}
     \log\left(1+\frac{\gamma\Lambda^2}{\kappa}\right).
\tag{7.3}
$$

**证明。** 式（7.1）的每个模式对应波数平面上面积 $(2\pi/L)^2$ 的一个单元。由于 $\kappa>0$，被积函数 $(\kappa+\gamma|\boldsymbol k|^2)^{-1}$ 在闭圆盘上有界连续，乘圆盘指示后仍 Riemann 可积，因为边界面积为零；去掉一个零波数格点或把半径改到相差一个网格步的截断都不影响极限。因此
$$
\lim_{L\to\infty}C_N(\boldsymbol 0)
=\frac{k_{\mathrm B}T}{(2\pi)^2}\int_{|\boldsymbol k|\le\Lambda}
 \frac{d^2\boldsymbol k}{\kappa+\gamma|\boldsymbol k|^2}
=\frac{k_{\mathrm B}T}{2\pi}\int_0^\Lambda
 \frac{k\,dk}{\kappa+\gamma k^2},
$$
直接积分便得到式（7.3）。

若定义毛细长度 $\ell=\sqrt{\gamma/\kappa}$，式（7.3）只通过 $\Lambda\ell$ 反映两个尺度的相对大小。在 $k\ll1/\ell$ 时，重力把每个模式的高度方差控制住了；若仍令 $\Lambda\to\infty$，式（7.3）则依旧对数发散。在固定 $L$ 时可以从格点和看见同样的短波问题：有重力和无重力的谱项之差为 $O(|\boldsymbol n|^{-4})$，其总和收敛，因此二者有相同的高频对数主项。

有限截止可以代表实验分辨率或连续模型开始失效的位置；这两种含义不同，不能用同一个数强行概括所有测量。尤其，二次模型建立在小坡度近似上，预测的坡度涨落若已过大，就不能把去掉截止后的结果直接当成真实流体表面。用界面涨落来解释液–气过渡区表观变宽的经典工作可参阅 [Buff、Lovett 与 Stillinger 的原论文](https://doi.org/10.1103/PhysRevLett.15.621)；本章只计算有限模态的高度统计，不为真实分子密度剖面指定模型。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　取 $N=1$，把式（7.1）写成两个余弦的和。求相隔 $\boldsymbol r=(L/2,0)$ 两点的高度差方差，并与单点方差比较。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　只保留一个非零波数对，写成 $b\cos(\boldsymbol k\cdot\boldsymbol r)+c\sin(\boldsymbol k\cdot\boldsymbol r)$。直接在实振幅 $b,c$ 上求方差、核对式（7.1）的复系数方差。若额外允许一个不受固定体积限制的常数高度，它何时能被 Gibbs 密度归一化，方差是多少？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　求 $\mathbb E|\nabla\eta(\boldsymbol 0)|^2$ 的有限和。固定 $\Lambda>0$、令 $L\to\infty$ 时，对 $\kappa>0$ 与 $\kappa=0$ 分别算出这个量的极限，比较其随 $\Lambda$ 增大时的主阶与式（7.3）的高度方差主阶。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　利用方形周期域、径向模态截止的符号反射和坐标交换对称性，证明
$$
\mathbb E|\eta(\boldsymbol r)-\eta(\boldsymbol 0)|^2
\le\frac{|\boldsymbol r|^2}{2}\mathbb E|\nabla\eta(\boldsymbol 0)|^2.
$$
固定有限 $N$ 时，再说明当 $\boldsymbol r\to\boldsymbol 0$，右侧恰好是左侧的二次主项。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　令 $\kappa=0$、$L$ 固定，比较 $\boldsymbol r=(L/2,0)$ 处的两点协方差与单点方差，当 $N\to\infty$ 它们如何变化？提示：把 $n_1$ 为奇数的格点向右平移一个单位，和偶数的格点比较。

</div>
