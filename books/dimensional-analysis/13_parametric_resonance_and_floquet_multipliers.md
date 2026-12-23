# 第十三章　两倍频率调弹簧，什么时候振幅会长大

推秋千可以在每一摆里直接施力，也可以在恰当的时刻改变它的有效长度。这两种作用写进方程并不一样：一种在右端加外力，另一种在已有的位移前改变系数。即使系数的变化取零均值，只要它与快振动的相位保持合拍，一阶平均里就能留下振幅的增长；轻微偏离也可能把增长抵消掉。本章用一个无量纲弹簧模型算出这条分界，并把有限慢时间上的近似与原方程是否真的长期不稳定分开验证。

## 13.1 在自然旋转的坐标中作平均

考虑
$$
\ddot q+[1+\epsilon(d+a\cos 2t)]q=0,\qquad 0<\epsilon\ll1,
$$
其中 $t$ 已按无扰自然频率无量纲化，$d$ 是无量纲刚度偏置，$a$ 是调制幅度。二者固定为实数；$\epsilon$ 足够小时每一瞬时刚度仍为正。状态 $X=(q,\dot q)^\mathsf T$。记
$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},
\qquad X(t)=R(t)Y(t).
$$
当 $\epsilon=0$ 时，$Y$ 不动；在 $\epsilon>0$ 时，直接代入得 $\dot Y=\epsilon B(t)Y$，其中
$$
B(t)=(d+a\cos 2t)
\begin{pmatrix}
\sin t\cos t&\sin^2t\\
-\cos^2t&-\sin t\cos t
\end{pmatrix}.
$$
矩阵 $B$ 以 $\pi$ 为周期，迹恒为零。记它的均值为 $\overline B$，利用 $\sin^2t=(1-\cos2t)/2$ 和 $\cos^2t=(1+\cos2t)/2$，
$$
\overline B=\frac14\begin{pmatrix}0&2d-a\\-2d-a&0\end{pmatrix}.
$$
调制项 $a\cos2t$ 本身平均为零，但与旋转坐标中的 $\sin^2t$ 或 $\cos^2t$ 相乘就不再平均为零。

**命题 13.1（对慢时间的近似）。** 对每个固定 $L>0$，当 $0\le t\le L/\epsilon$，
$$
Y(t)=e^{\epsilon t\overline B}Y(0)+O_L(\epsilon\|Y(0)\|).
$$

**证明。** 由线性方程，$\|Y(t)\|\le e^{\epsilon t\|B\|_\infty}\|Y(0)\|$，故在所述区间内 $\|Y\|=O_L(\|Y(0)\|)$、$\|\dot Y\|=O_L(\epsilon\|Y(0)\|)$。令 $P(t)=\int_0^t (B(s)-\overline B)ds$，它有界且周期。把波动项沿 $Y$ 分部积分，
$$
\epsilon\int_0^t(B(s)-\overline B)Y(s)\,ds
=\epsilon P(t)Y(t)-\epsilon\int_0^t P(s)\dot Y(s)\,ds.
$$
其大小不超过 $C_L\epsilon(1+\epsilon t)\|Y(0)\|$。再把两组积分方程相减，用系数 $\epsilon\|\overline B\|$ 作 Gronwall 估计，就得到结论。这里直接用了线性方程的状态界，不需要把有界振幅假设错误地套到整个 $\mathbb R^2$ 的线性场上。

## 13.2 不仅是初期增长，还可验证真正的周期谱

对固定 $\epsilon$，令 $\Phi_\epsilon(t)$ 为 $\dot Y=\epsilon B(t)Y$ 的基本矩阵，规定 $\Phi_\epsilon(0)=I$，写 $M_\epsilon=\Phi_\epsilon(\pi)$。因系数周期，$\Phi_\epsilon(k\pi)=M_\epsilon^k$；$M_\epsilon$ 的特征值称为一个周期的 Floquet 乘子。原坐标的一个周期矩阵是 $-M_\epsilon$，所以乘子符号虽变，模不变。这里的不稳定指存在初值沿周期采样指数增长，不要求每条解都增长。

**定理 13.2（主参数共振带的首阶判别）。**
若 $|a|>2|d|$，则对所有充分小的 $\epsilon>0$，原方程有指数增长的解，单位 $t$ 的增长率为
$$
\frac{\epsilon}{4}\sqrt{a^2-4d^2}+O(\epsilon^2).
$$
若 $|a|<2|d|$，则对所有充分小的 $\epsilon>0$，原方程每一份解都在 $t\ge0$ 有界。结论不含 $|a|=2|d|$ 的边界。

**证明。** 计算一个固定周期即可。基本矩阵的积分方程先给 $\Phi_\epsilon(t)=I+O(\epsilon)$ 在 $[0,\pi]$ 上一致；代回积分式得
$$
M_\epsilon=I+\epsilon\pi\overline B+O(\epsilon^2).
$$
Liouville 公式与 $\operatorname{tr}B(t)=0$ 给 $\det M_\epsilon=1$。令 $N_\epsilon=(M_\epsilon-I)/(\pi\epsilon)$，则 $N_\epsilon=\overline B+O(\epsilon)$。$\overline B$ 的特征值平方是 $(a^2-4d^2)/16$。

在第一种严格不等式下，$\overline B$ 有两个不同的实特征值，故由二次特征方程，$N_\epsilon$ 的两根仍为实数，分别等于 $\pm\sqrt{a^2-4d^2}/4+O(\epsilon)$。于是 $M_\epsilon$ 有一正乘子大于 $1$，另一乘子是其倒数；沿前者取初值，一个周期后模长按乘子放大。取该乘子的对数并除以 $\pi$ 给所列增长率。在第二种严格不等式下，$N_\epsilon$ 的特征根为非实共轭，$M_\epsilon$ 的乘子也非实共轭；结合行列式为 $1$ 知它们的模皆为 $1$。它们不同，所以 $M_\epsilon$ 可在复数域对角化，所有非负整数次幂有界。非整数周期的过渡由连续的 $\Phi_\epsilon$ 在固定周期上的有界性控制，原坐标的 $R(t)$ 也不放大范数。边界处特征值重合，上述连续判别不再决定原矩阵是否有界。

这里保留「固定 $a,d$ 且严格远离边界」是为了防止把一阶分界误写成有限 $\epsilon$ 的精确边界。更完整的参数图可见 [NIST DLMF 的 Mathieu 稳定图](https://dlmf.nist.gov/28.17)：标准式中的两个参数相应是 $1+\epsilon d$ 与 $-\epsilon a/2$。

## 习题

<div data-mb-exercise="ch13-ex01">

**习题 13.1。** 取 $d=0,a>0$。求 $\overline B$ 的增长特征向量，给出在该初值的位移主近似；说明取样的真实增长率为何仍需定理 13.2 的论证。

</div>

<div data-mb-exercise="ch13-ex02">

**习题 13.2。** 把调制换成 $a\cos(2t+\theta)$。证明平均矩阵与原平均矩阵正交共轭，因而首阶共振带不受 $\theta$ 影响。指出准确变化的是什么。

</div>

<div data-mb-exercise="ch13-ex03">

**习题 13.3。** 取 $a=0$。计算原方程的准确频率，并核对旋转坐标中平均矩阵给出的首阶频率偏置。若 $d\ne0$，它落在哪个判别区？

</div>

<div data-mb-exercise="ch13-ex04">

**习题 13.4。** 加入弱阻尼 $2\epsilon\gamma\dot q$，$\gamma\ge0$。在 $|a|>2|d|$ 的固定严格区域内，求阻尼后最大指数增长率的首阶式，并写出该式能判定增长或衰减的条件。

</div>

<div data-mb-exercise="ch13-ex05">

**习题 13.5。** 当 $a=2d\ne0$ 时，求平均系统的解。说明为何由它在慢时间上出现线性增长，不能断言原方程的准确周期谱属于哪一侧。

</div>
