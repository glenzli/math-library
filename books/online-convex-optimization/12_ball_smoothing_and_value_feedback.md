# 第十二章　只看损失值，怎样从球面抽样得到方向

烘焙炉的设定温度原本是 $x$。这一炉只能选比它高一格或低一格，成品出来才知道误差；下一炉的原料可能又不同。不能把两炉的误差直接相减当作同一个函数的变化。本章区分每轮允许测一次还是测两次，再证明一个适用于两者的公式：随机方向上的损失值给出的，恰好是一个局部平均函数的梯度。

## 12.1 先给试探留出空间

令 $K$ 是 $\mathbb R^d$ 中的紧凸决策集，且以原点为中心的闭球满足 $rB\subseteq K\subseteq RB$，其中 $0<r\le R$、$B=\{v:\|v\|\le1\}$。如果原来知道的是一个以 $a$ 为中心的内接球，平移坐标即可。取 $0<\delta<r$，令
$$
K_\delta=(1-\delta/r)K .
$$
对任意 $x=(1-\delta/r)z\in K_\delta$ 和 $v\in B$，
$$
x+\delta v=(1-\delta/r)z+(\delta/r)rv\in K.
\tag{12.1}
$$
这是两个可行点的凸组合。因而 $x+\delta v$ 和 $x-\delta v$ 都可以测量，$x$ 即使位于 $K_\delta$ 的边界也不例外。反过来，无论比较点 $z\in K$ 落在哪里，它在内缩集合里的代表点 $z_\delta=(1-\delta/r)z$ 至多移动了 $\delta R/r$。

以下假定每轮损失 $f:K\to\mathbb R$ 凸且 $L$-Lipschitz。用 $V$ 表示在闭单位球中按体积均匀抽取的点，用 $U$ 表示在单位球面上按表面积均匀抽取的点。$d=1$ 时，后者就是等概率抽取 $-1,1$。定义两种平均：
$$
F_\delta(x)=\mathbb E f(x+\delta V),\qquad
S_\delta(x)=\mathbb E f(x+\delta U).
$$
$F_\delta$ 对 $x\in K_\delta$ 凸，因为每个平移损失都是凸的；但是实际测到的点在球面，不在球内。别把 $S_\delta$ 和 $F_\delta$ 当成一个函数。

## 12.2 球面是球平均的边界，不是另一个梯度

**定理 12.1（球平均的梯度）。** $F_\delta$ 在 $K_\delta$ 上可取为一个可微函数的限制；在每个 $x\in K_\delta$，该函数的梯度由下式给出：
$$
\nabla F_\delta(x)=\frac d\delta\,\mathbb E[f(x+\delta U)U].
\tag{12.2}
$$

**证明。** 先设损失在 $\mathbb R^d$ 上光滑。把球平均写成对 $x+\delta B$ 的体积积分，逐坐标对被积函数求导，再用散度定理，把第 $i$ 个偏导的体积积分化为边界上 $f(y)n_i(y)$ 的面积积分。球面上 $n(x+\delta U)=U$；半径 $\delta$ 的球表面积是自身体积的 $d/\delta$ 倍，所以得到 (12.2)。$d=1$ 时，移动区间积分的导数是两端的函数值之差除以 $2\delta$，结论相同。

一般情形先用 $\widetilde f(y)=\inf_{z\in K}\{f(z)+L\|y-z\|\}$ 将 $f$ 延拓到全空间。取 $z=y$ 及 Lipschitz 下界可知它在 $K$ 上确实等于 $f$；每一个候选函数满足同一个 Lipschitz 界，故下确界也满足。用支撑在半径 $\varepsilon$ 球内的非负光滑积分核卷积，得到光滑的 $f_\varepsilon$，且 $|f_\varepsilon-\widetilde f|\le L\varepsilon$。其球平均和 (12.2) 的右边分别一致收敛（梯度误差至多 $dL\varepsilon/\delta$）。将光滑球平均在一条线段上的增量写成梯度的线积分并取极限，极限梯度连续，故极限函数可微且满足 (12.2)。最后 (12.1) 保证在 $K_\delta$ 的公式只读取 $K$ 上的原函数。

同一个方向可以比较这两种平均。独立于 $U$ 抽取半径 $\rho\in[0,1]$，令 $\mathbb P(\rho\le a)=a^d$，则极坐标体积公式给出 $\rho U$ 与 $V$ 同分布。由于 $\mathbb E\rho=d/(d+1)$，
$$
|S_\delta(x)-F_\delta(x)|\le \frac{L\delta}{d+1},\qquad
|F_\delta(x)-f(x)|\le \frac{dL\delta}{d+1}.
\tag{12.3}
$$
前一式用 $\|U-\rho U\|=1-\rho$，后一式用 $\|\rho U\|=\rho$。两式稍后分别用在实际测量点和固定比较点上。

**例题 12.2（一个尖角怎样变成一段斜坡）。** 取 $d=1$ 和 $f(z)=|z|$。在 $|x|\ge\delta$ 时，球平均等于 $|x|$；在 $|x|<\delta$ 时，把 $[x-\delta,x+\delta]$ 在零点分开积分，得
$$
F_\delta(x)=\frac{x^2+\delta^2}{2\delta},\qquad
F_\delta'(x)=\frac x\delta,\qquad S_\delta(x)=\delta.
$$
用 (12.2) 计算的导数是 $(|x+\delta|-|x-\delta|)/(2\delta)$，与上述结果相同。球面平均在这一段是常数，导数反而为零；这说明不能拿球面平均的梯度代替 (12.2)。

## 12.3 一次看值与两次看值

以下每轮先决定 $x$ 与损失函数 $f$，再独立抽取 $U$。单点反馈只报告 $f(x+\delta U)$；双点反馈允许在同一轮取得 $f(x+\delta U)$ 和 $f(x-\delta U)$。令
$$
G_1=\frac d\delta f(x+\delta U)U,\qquad
G_2=\frac{d}{2\delta}\bigl(f(x+\delta U)-f(x-\delta U)\bigr)U.
\tag{12.4}
$$

**命题 12.3（两种反馈，同一个平均方向）。** 对给定 $x,f$，二者的期望都是 $\nabla F_\delta(x)$。如果 $|f|\le M$，则 $\|G_1\|\le dM/\delta$；只用 Lipschitz 条件便有 $\|G_2\|\le dL$。

**证明。** $G_1$ 直接代入 (12.2)。将 $U$ 换成 $-U$ 后分布不变，故 $\mathbb E[f(x-\delta U)U]=-\mathbb E[f(x+\delta U)U]$；在 $G_2$ 中相减得到同一个期望。两条模长界分别用 $\|U\|=1$ 和 $|f(x+\delta U)-f(x-\delta U)|\le 2L\delta$。

当 $f$ 加常数 $b$，两种期望都不变，因为 $\mathbb E U=0$；但单点估计实际多出 $dbU/\delta$，而双点估计逐次完全不变。这解释了一个看似矛盾的现象：每轮同加一笔固定费用不改变后悔量，却可能让只能测一次的算法更难辨别方向。若损失能等本轮方向公布后才确定，则 (12.4) 的期望论证不成立；练习 12.5 展示即使每份损失都是常数也会出错。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 对 $K=[-2,2]\times[-1,1]$，取 $r=1$、$\delta=1/4$。写出 $K_\delta$，在 $x=(3/2,3/4)$ 检查任意单位方向的两个试探点如何保持可行。若改用 $x=(2,1)$，给一个不再可行的方向。最后算出 $z=(2,-1)$ 内缩时移动的长度。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 对一维损失 $f(z)=|z-a|$，给出 $F_\delta$ 和 $S_\delta$ 在全部 $x$ 上的分段表达式，验证它们的最大差是多少，以及在哪取到。只考虑两端试探都可行的 $x$，或直接将损失定义在全直线上。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对仿射损失 $f(z)=b+\langle a,z\rangle$，设 $c=f(x)$。利用球面对称性计算两个估计的期望及 $\mathbb E\|G_i-a\|^2$。结果如何依赖损失值原点 $b$？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 在 $d=1$ 对 $f(z)=z^2$ 求两个估计的全部可能取值，算出 $F_\delta$、$S_\delta$ 及其差。说明双点估计在这里为何没有随机误差。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 在 $d=1$，令 $x=0$，在看到本轮 $U\in\{-1,1\}$ 以后才选损失 $f_U(z)=(1+U)/2$。算出 $\mathbb E G_1$；为什么它不能当作任何被选损失的球平均梯度？若两次查询仍使用同一份被选损失，算出 $G_2$ 在这个特例中的值。

</div>
