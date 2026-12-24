# 第二十八章　Hilbert 变换的交换子怎样量出符号的振荡

在一个信号上先乘位置相关的增益，再做 Hilbert 变换，通常不同于先做变换再乘增益。常数增益不造成误差，变化也不必处处有界：只要它在任何一段区间上偏离自身平均值的程度可控，两步互换就只产生有界的二次能量误差。反过来，几乎不必知道信号的频率，拿相隔一段距离的两只窗口就能测出这一条件。本章把前面的二进停止区间、真实区间权重和有固定符号的实轴核接起来。

## 28.1 定义：测平均偏差，而不是测值的大小

在实轴上固定归一化
$$
Hf(x)=\frac1\pi\,\operatorname{p.v.}\int_{\mathbb R}\frac{f(y)}{x-y}\,dy .
$$
对任意非空有界区间 $I$，记 $\langle h\rangle_I=|I|^{-1}\int_I h$，并设
$$
b_I=\langle b\rangle_I,\qquad
\operatorname{osc}_I(b)=\langle |b-b_I|\rangle_I,\qquad
B=\|b\|_{\mathrm{BMO}}=\sup_I\operatorname{osc}_I(b).
$$
本章的符号 $b$ 为实值局部可积函数。上确界是对**所有**区间取，不是只对一棵固定的二进树取。加常数不改半范数；若半范数为零，每个区间上都几乎处处等于常数，用嵌套区间覆盖全线就得同一个常数。

对紧支光滑的输入、检验函数 $f,g$，用形式
$$
\langle T_b f,g\rangle
=\int_{\mathbb R}b(Hf)\overline g-\int_{\mathbb R}bf\,\overline{H^*g}
$$
定义 $T_b=[M_b,H]$，其中 $M_b$ 表示乘 $b$，内积对第一项线性。$Hf$ 与 $H^*g$ 在紧集上有界，可由主值积分在近处减去函数值看出；两个积分的另一因子有紧支集。这个定义不预设 $bf$ 平方可积。当两个检验窗口分离时，Fubini 定理直接给出核 $\bigl(b(x)-b(y)\bigr)/\bigl(\pi(x-y)\bigr)$。

**定理 28.1（实轴交换子判据）。** 上述分布形式在 $L^2(\mathbb R)$ 上延拓为有界算子，当且仅当 $b\in\mathrm{BMO}$。存在与 $b$ 无关的正数 $c,C$，使
$$
c\|b\|_{\mathrm{BMO}}\le\|T_b\|_{2\to2}\le C\|b\|_{\mathrm{BMO}} .
$$
这是 [Coifman、Rochberg 与 Weiss 的交换子理论](https://annals.math.princeton.edu/1976/103-3/p13) 在实轴上的情形。

**证明。** 有界性的上界在第 28.3 节证明，先用引理 28.2 控制指数权；反方向在第 28.4 节证明，由分离窗口引理 28.3 读出每个区间的平均偏差。下面给出这两步的完整估计。

## 28.2 局部停止区间给出指数积分

**引理 28.2（任意区间上的 John–Nirenberg 界）。** 有绝对常数 $a>0$ 和 $C_0<\infty$，使当 $0<B<\infty$ 时，对任意 $I$ 有
$$
\bigl\langle e^{a|b-b_I|/B}\bigr\rangle_I\le C_0 .
$$

**证明。** 从 $I$ 本身开始二等分，选出满足 $\langle|b-b_I|\rangle_J>2B$ 的极大真子区间。它们互不相交，其长度和不超过 $|I|/2$。每个所选子区间的父区间没有越阈，故 $\langle|b-b_I|\rangle_J\le 4B$，从而 $|b_J-b_I|\le 4B$。在所有所选子区间之外，二进分化给出 $|b-b_I|\le2B$，几乎处处成立。

在每个所选区间内以其自身均值重新开始。第 $k$ 层停止区间的总长度不超过 $2^{-k}|I|$。若一点没有进入第 $k+1$ 层，则最多累加 $k$ 次均值跳差和一次局部余项，得到 $|b(x)-b_I|\le (4k+2)B$。一直进入所有层的点集为零测集。对第 $k$ 层与第 $k+1$ 层之间的部分求和，
$$
 \bigl\langle e^{a|b-b_I|/B}\bigr\rangle_I
 \le \sum_{k=0}^\infty 2^{-k}e^{a(4k+2)} .
$$
例如取 $a=(\log 2)/8$ 即可。二进结构在这里只是每个起始区间内部的工具，并没有缩小所检验的区间族。

## 28.3 有界性上估计：解析共轭

这里使用一条带权定理作为输入，**不是**把前文二进鞅变换的结论原样套给 $H$：对所有普通区间上的 $A_2$ 权，
$$
[w]_{A_2}=\sup_I\langle w\rangle_I\langle w^{-1}\rangle_I<\infty
\quad\Longrightarrow\quad
\|H\|_{L^2(w)\to L^2(w)}\le C_H[w]_{A_2}.
$$
可取 [Hytönen 的 Calderón–Zygmund 带权定理](https://annals.math.princeton.edu/2012/175-3/p09) 的一维 Hilbert 变换特例。指数积分保证这一外部定理只在权常数一致受控的范围内使用。

**证明（上估计）。** 先设 $b$ 有界且 $B>0$。定义算子值整函数
$$
S(z)=M_{e^{zb}} H M_{e^{-zb}},\qquad z\in\mathbb C .
$$
有界乘法算子的指数在算子范数下展开，故 $S'(0)=T_b$。取半径 $r=a/(2B)$。若 $|z|=r$，权 $w=e^{2\operatorname{Re}(z)b}$ 满足
$$
\begin{aligned}
\langle w\rangle_I\langle w^{-1}\rangle_I
&=\bigl\langle e^{2\operatorname{Re}(z)(b-b_I)}\bigr\rangle_I
  \bigl\langle e^{-2\operatorname{Re}(z)(b-b_I)}\bigr\rangle_I\\
&\le C_0^2 .
\end{aligned}
$$
取模之后相位不影响输入、输出范数：
$$
\|S(z)f\|_2
=\|H(e^{-zb}f)\|_{L^2(w)}
\le C_H C_0^2 \|e^{-zb}f\|_{L^2(w)}
=C_H C_0^2\|f\|_2 .
$$
在这个圆上对 $\langle S(z)f,g\rangle$ 用 Cauchy 导数公式，就得 $\|T_b\|_{2\to2}\le C_H C_0^2/r$。若 $B=0$，交换子为零。

最后用 $b_N=\max(-N,\min(b,N))$ 处理一般符号。对任意可积 $h$ 和常数 $m$，
$$
\operatorname{osc}_I(h)\le 2\langle |h-m|\rangle_I .
$$
取 $m$ 为把 $b_I$ 截断后的值，利用截断函数不扩张，得到 $\|b_N\|_{\mathrm{BMO}}\le2B$。上面的算子界对所有 $N$ 一致。由 $|b_N|\le|b|$ 和局部支集，两个形式积分逐项收敛到 $T_b$ 的定义；于是极限形式仍有同一类型的界，稠密性给出唯一有界延拓。

## 28.4 必要性：不受核抵消影响的中位数测试

**引理 28.3（分离窗口下界）。** 给定长度为 $\ell$ 的区间 $I$，取任一侧同长区间 $J$，令间隙也等于 $\ell$。若 $T_b$ 有有界延拓，则存在 $F\subset J$、$|F|\ge\ell/2$，使单位向量 $v=1_F/\sqrt{|F|}$ 满足
$$
\|1_I T_b v\|_2\ge\frac{1}{12\pi\sqrt{2}}\operatorname{osc}_I(b).
$$
$J$ 可以按需选左或选右。

**证明。** 在 $J$ 取 $b$ 的一个中位数 $m$，即 $J\cap\{b\le m\}$ 与 $J\cap\{b\ge m\}$ 都至少占一半。把 $I$ 分为 $b\ge m$ 和 $b<m$ 两部分，选出对 $\int_I|b-m|$ 贡献较大的那部分，记为 $E$。由上一节的平均偏差不等式，
$$
\int_E |b-m|\ge \tfrac12\int_I|b-m|\ge \tfrac{\ell}{4}\operatorname{osc}_I(b).
$$
若 $E$ 在上侧，取 $F=J\cap\{b\le m\}$；若在下侧，取 $F=J\cap\{b\ge m\}$。这样 $b(x)-b(y)$ 在 $E\times F$ 上不变号，并且其模至少为 $|b(x)-m|$；又有 $\ell\le |x-y|\le 3\ell$，且分母也不变号。因此
$$
 |T_bv(x)|\ge \frac{\sqrt{|F|}}{3\pi\ell}|b(x)-m|
 \ge \frac{1}{3\pi\sqrt{2\ell}}|b(x)-m|,\qquad x\in E .
$$
这里可先用有统一点态界的光滑卷积逼近 $1_F$，使输入仍与 $I$ 分离。它们在 $L^2$ 和几乎处处意义收敛；分离使核项在 $I$ 上的测试积分受局部可积函数控制，所以有界延拓在 $I$ 上确由该核公式给出。最后用 $\int_E|T_b v|\le\sqrt{\ell}\,\|1_I T_b v\|_2$，就得到所称下界。若 $E$ 为空，所需下界为零，无须使用该积分估计。

**证明（下估计）。** 对每个 $I$ 套用引理，因 $\|v\|_2=1$，有 $\operatorname{osc}_I(b)\le 12\pi\sqrt{2}\,\|T_b\|_{2\to2}$。对所有 $I$ 取上确界即得。下一章还会用到引理保存的具体测试向量，而不仅是算子范数。

## 习题

<div data-mb-exercise="ch28-ex01">

**1. 平移和尺度。** 对 $a_0\in\mathbb R,\lambda>0$，令 $U_{a_0,\lambda}f(x)=\lambda^{-1/2}f((x-a_0)/\lambda)$。证明它与 $H$ 交换，并求 $U_{a_0,\lambda}^{-1}T_bU_{a_0,\lambda}$；说明所得符号的 BMO 半范数不变。

</div>

<div data-mb-exercise="ch28-ex02">

**2. 半轴阶跃。** 求 $b=1_{(0,\infty)}$ 的 BMO 半范数。用输入 $v=1_{(-2,-1)}$ 在 $I=(1,2)$ 上直接得到交换子非零的一个定量下界。

</div>

<div data-mb-exercise="ch28-ex03">

**3. 幂权检查。** 证明 $w(x)=|x|^\alpha$ 属于所有区间意义下的 $A_2$ 当且仅当 $-1<\alpha<1$，并求区间 $(0,r)$ 上两平均值乘积的精确值。

</div>

<div data-mb-exercise="ch28-ex04">

**4. 二次交换。** 对有界实值符号 $b$，用同一个共轭解析函数证明 $\|[M_b,[M_b,H]]\|_{2\to2}\le C\|b\|_{\mathrm{BMO}}^2$，并写出分离窗口上的积分核。

</div>

<div data-mb-exercise="ch28-ex05">

**5. 无界而允许的符号。** 证明 $b(x)=\log|x|$ 属于 BMO，求它在 $(0,r)$ 上的精确平均偏差。提示：把区间按离原点的距离是否至少等于区间长度分成两类。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
