# 第十章　逐层细节能量，怎样量出半阶以下的光滑

有些函数虽然有跳点，仍不算和所有粗糙信号一样坏。格子变窄后，它只有少数格内还在变化；把每层 Haar 细节的能量乘上尺度权，可能仍能求和。另一方面，分数 Sobolev 光滑度用的是函数平移以后改变了多少，它并不依赖格线画在哪里。我们要证明这两种尺度账在什么范围内相当，以及为什么恰在半阶遇到边界。

## 10.1 两种量先定义清楚

以下在 $L^2(\mathbb R)$ 中。写 $h_j=2^{-j}$，$P_j^{\mathrm H},Q_j^{\mathrm H}$ 为第三章的 Haar 格平均与第 $j$ 层细节投影。上标用来和第八章的四抽头投影区分。于是 $Q_j^{\mathrm H}=P_{j+1}^{\mathrm H}-P_j^{\mathrm H}$，且定理 3.4 给出的正交展开可写为 $f=\sum_{j\in\mathbb Z}Q_j^{\mathrm H}f$，在 $L^2$ 收敛。

**定义 10.1（分数差分与加权层能量）。** 对 $0<s<1$，设
$$
[f]_s^2=\int_{\mathbb R}\int_{\mathbb R}
\frac{|f(x)-f(y)|^2}{|x-y|^{1+2s}}\,dy\,dx,\qquad
\mathcal E_s(f)=\sum_{j\in\mathbb Z}2^{2sj}\|Q_j^{\mathrm H} f\|_2^2 .
$$
两量均可为 $+\infty$。本章把 $f\in L^2$ 且 $[f]_s<\infty$ 写成 $f\in H^s(\mathbb R)$。

用换元 $y=x+t$ 和 Tonelli 定理，还可写
$$
[f]_s^2=\int_{\mathbb R}\frac{\|\Delta_t f\|_2^2}{|t|^{1+2s}}\,dt,\qquad
\Delta_t f(x)=f(x+t)-f(x). \tag{10.1}
$$
这确实给通常的平方可积分数 Sobolev 范数：采用 $\widehat f(\xi)=\int e^{-ix\xi} f(x)\,dx$ 的约定，对每个 $t$ 用 Plancherel，再用 Tonelli，得
$$
[f]_s^2=\frac{C_s}{2\pi}\int_{\mathbb R} |\xi|^{2s}|\widehat f(\xi)|^2\,d\xi,\qquad
C_s=\int_{\mathbb R}\frac{|e^{iu}-1|^2}{|u|^{1+2s}}\,du .
$$
换元 $u=t\xi$ 给出幂权，$\xi=0$ 处不影响积分。$C_s$ 正且有限：零附近分子是 $O(u^2)$，无穷远分子有界；相应条件正是 $0<s<1$。加上 $\|f\|_2^2$ 后，与用频域权 $(1+|\xi|^2)^s$ 的范数平方等价，因为 $1+|\xi|^{2s}$ 和该权在 $|\xi|\le1$ 及 $|\xi|\ge1$ 各自相互有界。

## 10.2 真实差分控制格子里的差分

**命题 10.2（层能量上界）。** 对 $0<s<1$，有
$$
\mathcal E_s(f)\le \frac{[f]_s^2}{2(1-2^{-(1+2s)})}. \tag{10.2}
$$

**证明。** 记一个第 $j$ 层的格为 $I$，长 $h_j$，其平均为 $f_I$。平方展开给出恒等式
$$
\int_I |f-f_I|^2=\frac{1}{2h_j}\int_I\!\int_I |f(x)-f(y)|^2\,dy\,dx.
$$
按第三章的投影关系，$\|Q_j^{\mathrm H} f\|_2\le\|f-P_j^{\mathrm H}f\|_2$。对所有格求和，再乘 $h_j^{-2s}$ 并对 $j$ 求和。由 Tonelli，可以先看一对不同的 $x,y$ 的总权；只有 $h_j\ge |x-y|$ 的层可能把它们装在同一个格子。所有可能层的权之和不超过
$$
\tfrac12\sum_{j:\,h_j\ge|x-y|} h_j^{-1-2s}
\le \frac{|x-y|^{-1-2s}}{2(1-2^{-(1+2s)})},
$$
因为最后一层的权最多为 $|x-y|^{-1-2s}$，其余是逐次乘 $2^{-(1+2s)}$ 的几何级数。代回积分得（10.2）。

这个方向不需要 Haar 函数本身光滑。只要真实的所有位置差已经够小，同格差自然小。反过来要跨格比较，必须处理阶梯函数自身的跳点。

## 10.3 跨过格边时，改变的长度只和位移成正比

**引理 10.3（单层平移估计）。** 设 $g\in W_j^{\mathrm H}$，即 $g$ 属于第 $j$ 层的 Haar 细节空间。则
$$
\|\Delta_t g\|_2\le \sqrt8\,\min\{1,(2^j|t|)^{1/2}\}\|g\|_2. \tag{10.3}
$$

**证明。** $g$ 属于 $V_{j+1}^{\mathrm H}$，所以在宽 $\delta=h_j/2$ 的格上常值，记格值为 $b_k$。当 $0<t\le\delta$，只有每格末尾宽 $t$ 的那一段跨过格边，积分恰给
$$
\|\Delta_t g\|_2^2=t\sum_k|b_{k+1}-b_k|^2
\le4t\sum_k|b_k|^2=\frac{4t}{\delta}\|g\|_2^2.
$$
对于负的 $t$，通过平移积分变量知范数相同，故用 $|t|$。当 $|t|>\delta$，使用平移保范数得到 $\|\Delta_tg\|_2\le2\|g\|_2$；因为此时 $2^j|t|>1/2$，这也符合（10.3）。

**定理 10.4（半阶以下的范数等价）。** 对 $0<s<1/2$，存在有限正数 $a_s,b_s$，只依赖 $s$，使所有 $f\in L^2(\mathbb R)$ 满足
$$
a_s\mathcal E_s(f)\le[f]_s^2\le b_s\mathcal E_s(f). \tag{10.4}
$$
因此 $f\in H^s$ 当且仅当 $\mathcal E_s(f)<\infty$。在 $s=1/2$ 时，反向上界不成立。

**证明。** 左边就是（10.2）。先对有限层的和证明右边，记 $a_j=2^{sj}\|Q_j^{\mathrm H}f\|_2$，把不在有限和中的层的 $a_j$ 置零。若 $2^{-\ell-1}<|t|\le2^{-\ell}$，用（10.3）逐层取和得
$$
2^{s\ell}\|\Delta_t f\|_2
\le\sqrt8\sum_{j\in\mathbb Z} K_{\ell-j}a_j,\qquad
K_n=\begin{cases}
2^{-(1/2-s)n},&n\ge0,\\
2^{sn},&n<0 .
\end{cases}
$$
系数公式来自 $\min(1,2^{(j-\ell)/2})$ 乘 $2^{s(\ell-j)}$，所以 $\sum_n K_n<\infty$ 正需要 $0<s<1/2$。按 Cauchy–Schwarz，在每个 $\ell$ 处有 $(\sum_n K_n a_{\ell-n})^2\le(\sum_n K_n)\sum_n K_n a_{\ell-n}^2$，然后对 $\ell$ 求和，得到
$$
\sum_\ell\left(\sum_nK_n a_{\ell-n}\right)^2
\le \left(\sum_n K_n\right)^2\sum_j a_j^2 .
$$
将正、负 $t$ 的积分分到上述二进尺度上，每个正侧区间的 $\int t^{-1-2s}dt$ 等于 $2^{2s\ell}(2^{2s}-1)/(2s)$。在（10.1）中与上式配对，得到右边，常数只依赖 $s$。若 $\mathcal E_s(f)<\infty$，取越来越多层的有限部分和，由第三章知它们在 $L^2$ 中趋于 $f$，所以每个 $t$ 的平移差也在 $L^2$ 中趋近。对（10.1）用 Fatou 引理，得到最终估计；若能量无穷，右边的上界当然无须再证。

在端点 $s=1/2$，取单个 Haar 函数 $\psi_{0,0}$，其 $\mathcal E_{1/2}$ 为 $1$。但在它的一个跳点两侧相距 $u,v>0$ 的小邻域内，被积的平方差为正的常数，分母为 $(u+v)^2$。限制到 $0<v<u<\varepsilon$ 后，二重积分至少为常数乘 $\int_0^\varepsilon u^{-1}du$，故 $[\psi_{0,0}]_{1/2}=\infty$。所以证明需要的 $s<1/2$ 在这个方面不是估计过松。若 $1/2<s<1$，同一个例子也使反向上界失败。

## 延伸阅读

Haar 系统在更广的 $L^p$ Sobolev 空间中的收敛与端点问题，可参见 A. Seeger 与 T. Ullrich 的研究论文 [Haar projection numbers and failure of unconditional convergence in Sobolev spaces](https://arxiv.org/abs/1507.01211)。本章只处理 $L^2$ 的正阶差分范数，不从这里推出一般 $p$ 或负光滑度的结论。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 对 $f=\mathbf1_{[0,L]}$、$L>0$，精确算出 $0<s<1/2$ 时的 $[f]_s^2$，并说明 $1/2\le s<1$ 时为什么无穷。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 对单位范数的单个 Haar 函数 $f=\psi_{j,k}$，求 $\mathcal E_s(f)$，并用二重积分换元给出 $[f]_s$ 与 $[\psi_{0,0}]_s$ 的缩放关系（$0<s<1/2$）。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 在依次相邻的三个宽为 $\delta>0$ 的格子上，一个阶梯函数取 $1,3,-1$，其余格取零。求 $0<t\le\delta$ 时 $\|\Delta_tg\|_2^2$ 的精确值和 $\|g\|_2^2$，核对引理 10.3 中使用的跳差总和估计。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 对定理 10.4 证明中的卷积核 $K_n$，求出 $\sum_n K_n$ 的闭式，指出 $s\downarrow0$ 和 $s\uparrow1/2$ 时分别是哪一侧的级数变得不可求和。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 若 $0<s<1/2$ 且 $f\in H^s$，证明 $2^{sJ}\|f-P_J^{\mathrm H}f\|_2\to0$ 当 $J\to+\infty$。再构造一个 $L^2$ 函数，虽有 $\|f-P_J^{\mathrm H}f\|_2=O(2^{-sJ})$，却不属于 $H^s$。

</div>
