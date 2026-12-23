# 第十五章　带权极大算子的损失，最少要付多少

知道每道阈值上有多少超标位置，还不等于知道把所有阈值的贡献加起来有多大。上一章给出的指数 $p$ 弱型界，若直接代入层蛋糕公式，会遇到积分 $\int_1^\infty d\lambda/\lambda$。这里换一条路：先做两次真正的带权平均，每一次都保持一个概率平均，再把它们拼回原来的长度平均。这样既得到强型界，也算出权重恶化时不能再降低的幂次。

## 15.1 用测度本身归一化网格平均

在固定二进网格 $\mathcal D$ 上，设 $\mu=u(x)\,dx$，其中 $u$ 几乎处处正且局部可积。定义
$$
M^\mathcal D_\mu h(x)=\sup_{x\in I\in\mathcal D}
\frac{1}{\mu(I)}\int_I |h|\,d\mu .
$$
这与前章不同：这里换掉的是**每次平均**所用的测度，而不只是输入、输出的范数。

**引理 15.1（不向权重收费的平均）。** 对 $r>1$，有 $\|M^\mathcal D_\mu h\|_{L^r(\mu)}\le r'\|h\|_{L^r(\mu)}$，其中 $r'=r/(r-1)$。常数不依赖 $u$，也不要求它满足 $A_p$ 条件。

**证明。** 如上一章，先限制在有限个尺度，把平均超过 $\lambda$ 的极大区间不交并起来，记所得超水平集为 $E_\lambda$。各区间的 $\mu$ 平均本身超过 $\lambda$，所以
$$
\lambda\mu(E_\lambda)\le\int_{E_\lambda}|h|\,d\mu .
$$
这比把右侧直接放宽成全空间积分多保留了一个信息：在右侧的位置，截断极大值 $H$ 同样超过 $\lambda$。乘以 $r\lambda^{r-2}$ 后从零积到无穷，由 Tonelli 交换积分，得到
$$
\int H^r\,d\mu\le\frac{r}{r-1}\int |h|H^{r-1}\,d\mu .
\tag{15.1}
$$
截断只含有限个尺度，每个尺度的范数由 Jensen 控制，故 $H\in L^r(\mu)$，可用 Hölder 并消去 $\|H\|_{L^r(\mu)}^{r-1}$（为零时结论直接成立）。扩大尺度范围并单调收敛，得到所需的全网格结论。

## 15.2 两次带权平均拼回长度平均

**定理 15.2（网格上的强型界）。** 设 $1<p<\infty$，$K=[w]_{A_p(\mathcal D)}<\infty$。那么
$$
\|M_{\mathcal D}f\|_{L^p(w)}
\le p^{1/(p-1)}p'\,K^{1/(p-1)}\|f\|_{L^p(w)} .
\tag{15.2}
$$

**证明。** 写 $\sigma=w^{-1/(p-1)}$，把下标 $w,\sigma$ 理解为相应的密度测度。令
$$
H=M^\mathcal D_\sigma(f/\sigma),\qquad G=\frac{H^{p-1}}{w}.
$$
在每个网格区间 $I$ 上，$\langle|f|\rangle_I$ 等于 $\sigma(I)/|I|$ 乘以 $|f|/\sigma$ 的 $\sigma$ 平均。在 $I$ 上的任一点，后一个平均不大于 $H$。另一方面，$A_p$ 条件给出 $(\sigma(I)/|I|)^{p-1}\le K |I|/w(I)$。这两步合起来得到
$$
\big(\langle|f|\rangle_I\big)^{p-1}
\le \frac{K}{w(I)}\int_I H^{p-1}\,dx
=\frac{K}{w(I)}\int_I G\,w(x)\,dx.
\tag{15.3}
$$
上确界给出 $(M_{\mathcal D}f)^{p-1}\le K M^\mathcal D_w G$。先用引理 15.1 的 $r=p'$ 版本控制右边，常数是 $p$；用
$$
\|G\|_{L^{p'}(w)}^{p'}
=\int H^p w^{1-p'}\,dx=\|H\|_{L^p(\sigma)}^p
$$
将它换回 $H$ 的范数。再对 $H$ 用引理的 $r=p$ 版本，常数是 $p'$，且
$$
\|f/\sigma\|_{L^p(\sigma)}^p
=\int |f|^p\sigma^{1-p}\,dx=\|f\|_{L^p(w)}^p .
$$
这些等式也保证中间各次平均所需的局部可积性。最后得到 (15.2)。这一证明是 [Lerner 的初等方法](https://u.math.biu.ac.il/~lernera/pams3.pdf) 在一维网格上的实现；$A_p$ 特征的最优指数见 [Buckley 的原论文](https://mural.maynoothuniversity.ie/id/eprint/2558/)。

## 15.3 换一下网格，别让固定边界切断区间

标准二进网格没有任何区间横过零。定义三个网格
$$
\mathcal D^\tau
=\left\{2^k\bigl[j+(-1)^k\tau,j+1+(-1)^k\tau\bigr):\ j,k\in\mathbb Z\right\},
\qquad
\tau\in\{0,1/3,2/3\}.
$$
较粗一层的左、右端点都在细层端点上：以细层的 $2^k$ 为单位，粗细偏移之差是 $-3(-1)^k\tau$，恰为整数。因此每一族确实有二进嵌套。

**引理 15.3（三格覆盖）。** 每个有界区间 $I$ 都包含于某个 $J\in\mathcal D^\tau$，且 $|J|\le6|I|$（当 $|I|>0$）。

**证明。** 选满足 $2^k>3|I|$ 的最小尺度，于是 $2^k\le6|I|$。在这个尺度上，三个网格所有边界点合起来等距，间隔为 $2^k/3$。因而 $I$ 的闭包至多撞上一处边界。选一个没有边界穿过其闭包的网格，$I$ 就整体落在那一层的某个网格区间里。

于是 $Mf\le6\max_\tau M_{\mathcal D^\tau}f$。对每一网格，$[w]_{A_p(\mathcal D^\tau)}\le[w]_{A_p}$。用 $\max(a,b,c)^p\le a^p+b^p+c^p$ 与 (15.2)，得
$$
\|Mf\|_{L^p(w)}\le 6\,3^{1/p}p^{1/(p-1)}p'\,[w]_{A_p}^{1/(p-1)}
\|f\|_{L^p(w)}.
\tag{15.4}
$$
反之，强型必蕴含前章的弱型估计，再由区间测试得到 $w\in A_p$。这就给出实线普通极大算子强型有界的充要条件。不需要让任意区间都硬塞进同一个网格。

## 15.4 指数最优不是说前面的常数最小

取 $0<\varepsilon<1/2$，
$$
w_\varepsilon(x)=|x|^{(p-1)(1-\varepsilon)},\qquad
f_\varepsilon(x)=x^{-1+\varepsilon}\mathbf1_{(0,1)}(x),
$$
这里在 $(0,1)$ 以外将 $f_\varepsilon$ 定义成零。前章的幂权计算给 $[w_\varepsilon]_{A_p}\asymp_p\varepsilon^{-(p-1)}$，即上下界只差依赖 $p$ 的正因子。另一方面，
$$
\int_0^1 |f_\varepsilon|^p w_\varepsilon=\int_0^1 x^{-1+\varepsilon}\,dx=1/\varepsilon.
$$
在 $0<x<1$，从零到 $x$ 的平均是 $x^{-1+\varepsilon}/\varepsilon$。若定义要求点在区间内部，用从零延到 $x$ 右边的开区间逼近即可。于是 $\|Mf_\varepsilon\|_{L^p(w_\varepsilon)}\ge\varepsilon^{-1}\|f_\varepsilon\|_{L^p(w_\varepsilon)}$。若用任何 $\gamma<1/(p-1)$ 的幂替代 (15.4)，右侧范数比只按 $\varepsilon^{-(p-1)\gamma}$ 增长，不能支撑左侧。因此最优的是权特征的指数；(15.4) 并未宣称前面的系数不能改进。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 用区间 $[0,1)$、两半和四个等分小区间构成三个尺度。四格的 $\mu$ 质量为 $(1,1,2,4)$，$h$ 在四格恒为 $(0,6,1,2)$。算截断极大值在四格的值，并在 $\lambda=2$ 时核验引理证明中的局部超水平估计。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 在定理 15.2 中取 $p=3,w=s^2$，其中 $s>0$。写出 $\sigma$，直接代入计算 $\|G\|_{L^{3/2}(w)}$ 和 $\|f/\sigma\|_{L^3(\sigma)}$，并由两次引理算出 (15.2) 的前置常数。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对 $I=[-1/8,1/8]$，标准网格能否找到任何包含 $I$ 的区间？用 15.3 节的方法选择尺度并列出两个能容纳 $I$ 的平移网格区间。各区间与 $I$ 的长度比是多少？

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 在 15.4 节取 $p=2$，求 $(0,1)$ 上的局部权特征和 $\|f_\varepsilon\|_{L^2(w_\varepsilon)}^2$。若有人建议把 (15.4) 的指数改成 $1/2$，用这一族例子判断它是否可能（利用 (14.4) 的全局上界）。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 若 $M_c$ 只允许以 $x$ 为中心的平均，证明 $M_c f\le Mf\le2M_cf$。由此说明 $A_p$ 强型充要条件和最优权指数是否依赖于在实线上使用居中版本。

</div>
