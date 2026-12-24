# 第十八章　拍一条直边，为什么能测出一个方向的清晰度

把黑白卡上的直边拍下来，模糊不是让边的位置凭空变宽，而是让原来一步跃迁的亮度变成一段平滑过渡。沿着边走，亮度不应改变；沿着边的法线走，过渡的斜率正好量到点扩散沿法线投影后的形状。从这条一维曲线可以读出镜头像这一个方向传多少对比，但读不出完整的二维模糊。本章先在连续模型里把这层关系算清，然后把像素面积的影响同镜头本身分开。

## 18.1　把硬边卷积成过渡曲线

设图像平面的模糊在所选小区域内为线性移不变，点扩散函数 $p\in L^1(\mathbb R^2)$ 非负且 $\int p=1$。试验卡提供强度阶跃
$$
f(\mathbf x)=B+C\,\mathbf1_{\{\mathbf n\cdot\mathbf x\ge s_0\}},
\qquad \|\mathbf n\|_2=1,\quad C\ne0 .
\tag{18.1}
$$
$B$ 是一侧基线，$C$ 是两侧强度差，可以是负的。记 $s=\mathbf n\cdot\mathbf x-s_0$、取与 $\mathbf n$ 垂直的单位向量 $\mathbf t$。定义法线方向的线扩展函数及其累积量
$$
L_{\mathbf n}(u)=\int_{\mathbb R}p(u\mathbf n+v\mathbf t)\,dv,\qquad
E_{\mathbf n}(s)=\int_{-\infty}^s L_{\mathbf n}(u)\,du.
\tag{18.2}
$$
$E$ 称边扩展函数，$L$ 称线扩展函数。后一名称说的是沿切向收拢整条平行线的数据，而不是沿穿过点扩散中心的单条线取值。

**定理 18.1（直边的像与法线投影）。** 卷积像为 $(p*f)(\mathbf x)=B+C E_{\mathbf n}(s)$。归一化边扩展曲线绝对连续，导数几乎处处等于 $L_{\mathbf n}$，且 $E_{\mathbf n}(-\infty)=0,\ E_{\mathbf n}(+\infty)=1$。

**证明。** 常量经质量为一的 $p$ 卷积保持不变；阶跃部分在积分变量 $\mathbf z$ 上的条件是 $\mathbf n\cdot(\mathbf x-\mathbf z)\ge s_0$，也就是 $\mathbf n\cdot\mathbf z\le s$。在正交坐标 $(u,v)$ 中用 Tonelli，所得便是 (18.2)。同样可得 $\int_{\mathbb R}L_{\mathbf n}=1$，且 $L_{\mathbf n}\ge0$。$L^1$ 函数的原函数在有限区间上绝对连续，给导数与两端极限。测到反向明暗边时，除以带符号的 $C$ 后，所得仍是该法线下同一种归一化过渡。

## 18.2　方向 MTF 是二维传递函数的一条径向切片

以周每长度单位为频率，记
$$
P(\boldsymbol\xi)=\int_{\mathbb R^2}p(\mathbf z)e^{-2\pi\mathrm i\boldsymbol\xi\cdot\mathbf z}\,d\mathbf z .
$$
这个复量是归一化的光学传递函数（OTF）；它的模为调制传递函数（MTF）。两者不要互换，有偏斜的模糊可以显著改变相位而不一定改变模。

**命题 18.2（单边的频率切片）。** 对所有实 $\nu$，
$$
\mathcal F_1[L_{\mathbf n}](\nu)=P(\nu\mathbf n),\qquad
\operatorname{MTF}_{\mathbf n}(\nu)=|\mathcal F_1[E_{\mathbf n}'](\nu)|.
\tag{18.3}
$$
若边坐标的原点误差仅是常量平移 $a$，则测得的复值添乘 $e^{-2\pi\mathrm i\nu a}$，模保持不变。

**证明。** 将 $L_{\mathbf n}$ 的定义放入一维 Fourier 积分：核 $e^{-2\pi\mathrm i\nu u}$ 不含切向 $v$，二重积分绝对收敛，正是 $P(\nu\mathbf n)$。这也是[投影切片公式](08_radon_slices_and_filtered_backprojection.md)在直边标定中的一次使用。平移后的线扩展为 $L_{\mathbf n}(s-a)$，换变量得相位因子，取模为一。若不是常量平移，而是法线方向估错，则改变的是切片方向或取样位置，不能只除掉一个相位。

**例 18.3（不同方向宽度不同的高斯模糊）。** 二维中心高斯点扩散的协方差为正定 $\Sigma$ 时，投影到单位法线的方差是 $\sigma_{\mathbf n}^2=\mathbf n^{\mathsf T}\Sigma\mathbf n$。一维高斯积分给
$$
   \operatorname{MTF}_{\mathbf n}(\nu)=
   e^{-2\pi^2\nu^2\,\mathbf n^{\mathsf T}\Sigma\mathbf n}.
\tag{18.4}
$$
例如两坐标方差分别为 $4,1$ 且不相关时，较模糊的一轴达到半对比的空间频率只有另一轴的一半。不同方向的数据可用来估计这个低维高斯参数，但对任意点扩散，仅一条直边远不够：$p(u\mathbf n+v\mathbf t)=l(u)k(v)$ 任换另一个质量为一的 $k$，都会留下同一个 $L_{\mathbf n}=l$。

## 18.3　连续像素积分也是卷积，采样是紧接着的另一件事

取感光矩形的实际宽与高为 $w_x,w_y>0$，以其中心作坐标原点。若感光灵敏度在矩形内均匀，读数是到达图像的面积平均，令 $r$ 为矩形指示函数除以面积，则连续扩散变为 $p_{\mathrm{eff}}=p*r$。由可积卷积的乘积公式，令 $\operatorname{sinc} x=\sin(\pi x)/(\pi x)$、$\operatorname{sinc}0=1$，方向的有效传递为
$$
P_{\mathrm{eff}}(\nu\mathbf n)=P(\nu\mathbf n)
   \operatorname{sinc}(\nu n_xw_x)\operatorname{sinc}(\nu n_y w_y).
\tag{18.5}
$$
矩形核分离成两个一维均匀核，直接分别积分得两个 sinc。式 (18.5) 包含像素面积平滑，但仍没有放上离散格点。若两个 sinc 中一个为零，该频率的光学值不可由这一像素读数除出来；趋近零又会放大测量误差。实际量到的通常应注明是“光学与像素积分的合成 MTF”或明确说明校正了什么。下一章才把直边斜放到格点上，说明何处的拟合数据能比像素间距密、何处还是会混叠。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** $p$ 是矩形 $[-2,2]\times[-1,1]$ 上的均匀密度。写出水平、竖直法线的 $L$ 与水平法线的 $E$，再比较 $\nu=1/4$ 的两条方向 MTF。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 设高斯扩散的 $\Sigma=\begin{pmatrix}4&1\\1&1\end{pmatrix}$。算两坐标轴和两条对角法线的方差，并指出怎样用轴向观测和任意一条对角观测推出协方差项。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 若 $p$ 的中心沿 $\boldsymbol\zeta=(1/2,1/3)$ 平移，对法线 $\mathbf n=(3,4)/5$，线扩展曲线平移多少？复传递函数与 MTF 各怎样变？

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 像素感光面宽高 $1,2$。假设镜头像在两坐标方向的光学 MTF 在 $\nu=1/2$ 都是 $4/5$，求像素积分后的两个值。哪一方向不能从该频率反推光学值？

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 让两个 PSF 的横向密度都为同一个标准高斯，纵向密度分别是 $[-1,1]$ 与 $[-2,2]$ 的归一化均匀密度。它们对法线水平的直边是否可区分？给出一个频率，使法线竖直的实验可以区分。

</div>

[解答见本册习题解答](SOLUTIONS.md#第十八章)。
