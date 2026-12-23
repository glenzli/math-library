# 第十五章　单摆接近分界轨道时，为什么周期发散

单摆在底部附近摆动时，每次往返大致用时相同。把能量逐渐调到恰好足以翻过最高点，摆锤却会在最高点附近花掉越来越多的时间。相图上，来回摆与整圈转被一个穿过鞍点的能级分开。本章分别从这一能级的两侧算周期：两侧都有对数发散，系数却不一样。作用量本身反而有有限极限；真正出问题的是它随能量变化的斜率。

## 15.1　把一个往返周期化成实积分

在相柱面 $(q,p)\in(\mathbb R/2\pi\mathbb Z)\times\mathbb R$ 上，取经过无量纲化的理想摆
$$
H(q,p)=\frac{p^2}{2}+V(q),\qquad V(q)=1-\cos q .
$$
Hamilton 方程是 $\dot q=p,\ \dot p=-\sin q$。$(0,0)$ 是势阱底部，$(\pi,0)$ 是鞍点，临界能量为 $2$。当 $0<E<2$，一个摆动轨道在 $-q_{\max}$ 和 $q_{\max}$ 之间往返。下标 $\mathrm{lib}$ 表示来回摆动，$\mathrm{rot}$ 表示绕整圈转动。记
$$
k=\sqrt{E/2},\qquad q_{\max}=2\arcsin k.
$$
从底部 $q=0$ 向正方向出发，到第一次停下的位置 $q_{\max}$ 是四分之一周期。将 $\sin(q/2)=k\sin\varphi$ 代入
$$
\frac{T_{\mathrm{lib}}(E)}4
=\int_0^{q_{\max}}\frac{dq}{\sqrt{2(E-V(q))}}.
$$
根号成为 $2k\cos\varphi$，而 $dq=2k\cos\varphi\,d\varphi/\sqrt{1-k^2\sin^2\varphi}$；于是
$$
T_{\mathrm{lib}}(E)=4K(k),\qquad
K(k)=\int_0^{\pi/2}\frac{d\varphi}{\sqrt{1-k^2\sin^2\varphi}}. \tag{15.1}
$$
在每个固定的 $E<2$，角 $\varphi$ 末端的被积函数有限；发散发生在 $E\to2^-$ 的极限，不是任一普通转向点就会耗掉无限时间。

## 15.2　哪一段积分给出对数，哪一段给出常数

**命题 15.1。** 当 $\delta=1-k^2\downarrow0$ 时，
$$
K(k)=\log\frac{4}{\sqrt{\delta}}+o(1). \tag{15.2}
$$

**证明。** 换成 $x=\cos\varphi$，于是
$$
K(k)=\int_0^1\frac{dx}{\sqrt{1-x^2}\sqrt{\delta+(1-\delta)x^2}}.
$$
先把第二个根号中的 $\delta+(1-\delta)x^2$ 替换成 $\delta+x^2$。由于
$$
(1-\delta)(\delta+x^2)\le\delta+(1-\delta)x^2\le\delta+x^2,
$$
对于 $0<\delta<1/2$，替换误差不大于 $O(\delta)$ 乘替换后的积分。在 $0\le x\le1/2$，该积分由常数倍的 $\int_0^{1/2}dx/\sqrt{\delta+x^2}$ 控制；在 $1/2\le x\le1$，只需积分 $2/\sqrt{1-x^2}$。所以替换误差是 $O(\delta(1+\log(1/\delta)))=o(1)$。

从替换后的积分中减去
$$
\int_0^1\frac{dx}{\sqrt{\delta+x^2}}
=\operatorname{arsinh}(1/\sqrt{\delta})
=\log\frac{2}{\sqrt{\delta}}+o(1).
$$
差的被积函数被 $\bigl[(1-x^2)^{-1/2}-1\bigr]/x$ 控制；这个函数在零点附近是 $O(x)$，在 $1$ 附近可积。由支配收敛，差趋于
$$
\int_0^1\frac{(1-x^2)^{-1/2}-1}{x}\,dx
=\int_0^{\pi/2}\frac{1-\cos\alpha}{\sin\alpha}\,d\alpha
=\log2 .
$$
这里用 $x=\sin\alpha$，最后的被积函数是 $\tan(\alpha/2)$。两项相加即得（15.2）。$\square$

在摆动支，$\delta=(2-E)/2$，所以
$$
T_{\mathrm{lib}}(E)=2\log\frac{1}{2-E}+4\log(4\sqrt2)+o(1)
\qquad(E\to2^-). \tag{15.3}
$$
这比只说「周期很长」更具体：主发散对数的系数固定，且减去主项后仍有可算的常数。完整椭圆积分的更高阶展开可对照 [NIST DLMF §19.12](https://dlmf.nist.gov/19.12#E1)。

## 15.3　松手让它绕一整圈，发散系数少一半

若 $E>2$，动量不会碰到零，正向和负向形成两个整圈转动的轨道。正向周期是
$$
T_{\mathrm{rot}}(E)=\int_{-\pi}^{\pi}\frac{dq}{\sqrt{2(E-V(q))}}
=\frac{4}{\sqrt{2E}}\,K\!\left(\sqrt{2/E}\right).
$$
后一等式用 $V(q)=2\sin^2(q/2)$，再按 $q$ 的奇偶性折叠积分。负向绕完相同的角距离，周期相等。此时 $\delta=(E-2)/E$，由（15.2）得到
$$
T_{\mathrm{rot}}(E)=\log\frac{1}{E-2}+2\log(4\sqrt2)+o(1)
\qquad(E\to2^+).
$$
在这个式子里，把 $4/\sqrt{2E}$ 换成 $2$ 所带来的误差为 $O((E-2)\log(1/(E-2)))$，所以常数项也保住了。摆动有两个转向区，且通过每个区附近时要往返；转动则一直同向，绕一圈只经过一个最高点。两种计时的区别已明确体现于两条积分式，不能把它们当同一条光滑周期族。

## 15.4　作用量只长出一个尖斜率，并不发散

**命题 15.2（分界附近的作用量）。** 按实际运动方向取 $\oint p\,dq$，摆动的弧度作用量是
$$
I_{\mathrm{lib}}(E)=\frac1\pi\int_{-\pi}^\pi\sqrt{2(E-V(q))_+}\,dq,
\qquad (u)_+=\max\{u,0\}.
$$
当 $0<E<2$ 时，$I'_{\mathrm{lib}}(E)=T_{\mathrm{lib}}(E)/(2\pi)$。令 $I_{\mathrm{lib}}(2)$ 表示从摆动侧取的连续极限，则
$$
I_{\mathrm{lib}}(2)=\frac8\pi,\qquad
I_{\mathrm{lib}}(2)-I_{\mathrm{lib}}(E)
=\frac{2-E}{\pi}\log\frac1{2-E}+O(2-E). \tag{15.4}
$$
转动支只走动量的一支，且 $I_{\mathrm{rot}}(2^+)=4/\pi$。

**证明。** 摆动时正动量支从左向右走，负动量支从右向左走，所以两段的 $p\,dq$ 都为正；这给出系数 $1/\pi$。为避免在移动端点处直接求导，使用
$$
\sqrt{2(E-V(q))_+}
=\frac1{\sqrt2}\int_0^E \mathbf1_{\{u>V(q)\}}(u-V(q))^{-1/2}\,du,
$$
其中被积函数在 $u\le V(q)$ 定义为零。Tonelli 定理允许交换积分，内层 $q$ 积分是能量为 $u$ 时半周时间的 $\sqrt2$ 倍。因此
$$
I_{\mathrm{lib}}(E)=\frac1{2\pi}\int_0^E T_{\mathrm{lib}}(u)\,du.
$$
由（15.1），$T_{\mathrm{lib}}$ 在开区间中连续；取任意紧能量子区间，椭圆积分的被积函数有统一上界。故可求导。取 $E\to2^-$ 时，被积函数在 $q$ 区间上有界，且趋于 $2\cos(q/2)$；积分值是 $8$，母式给出 $8/\pi$。把（15.3）积分到端点，并用 $\int_0^h\log(1/u)\,du=h\log(1/h)+h$，得到（15.4）。

正向转动的作用量为 $(2\pi)^{-1}\int_{-\pi}^{\pi}\sqrt{2(E-V(q))}\,dq$。同样的支配收敛给出 $4/\pi$。两个极限不相等，因为所积的有向圈不同；这不是同一圈上的作用量突然跳了一下。$\square$

以弧度计的摆动频率是 $2\pi/T_{\mathrm{lib}}$，在这里趋于零。于是上一章的定理不能统一覆盖一列越来越靠近分界的摆动轨道。这已经解答上章留下的条件问题；它并没有计算外部参数缓变时实际穿越分界的轨道。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**15.1** 小能量时由（15.1）推导 $T_{\mathrm{lib}}(E)=2\pi(1+E/8+O(E^2))$，给出对整个积分区间有效的余项说明，并和势能二次近似的结果比较。

</div>

<div data-mb-exercise="ch15-ex02">

**15.2** 改用 $H=p^2/2+\gamma(1-\cos q)$，其中 $\gamma>0$。通过显式缩放时间、动量和能量，求 $E\to(2\gamma)^-$ 时摆动周期的对数与常数两项；再求此侧作用量的极限。

</div>

<div data-mb-exercise="ch15-ex03">

**15.3** 对 $E>2$ 分别求正、负转动的作用量。比较按实际运动方向积分与两支都沿 $q$ 增大积分的答案，并解释为什么方向选择不影响周期。

</div>

<div data-mb-exercise="ch15-ex04">

**15.4** 证明 $T_{\mathrm{lib}}(E)$ 在 $(0,2)$ 上严格递增而 $T_{\mathrm{rot}}(E)$ 在 $(2,\infty)$ 上严格递减。再用 $T/(2\pi)$ 与作用量导数的关系，判定两支作用量的严格凸凹性；转动支的导数请直接由积分证明。

</div>

<div data-mb-exercise="ch15-ex05">

**15.5** 在分界能量 $E=2$ 的正动量支，从 $q(0)=0$ 出发。求到达 $0<q<\pi$ 的时间，并据此求 $\lim_{t\to\infty}e^t(\pi-q(t))$。判定这条轨道是否周期，并用 Hamilton 方程在鞍点的线性化核对衰减率。

</div>
