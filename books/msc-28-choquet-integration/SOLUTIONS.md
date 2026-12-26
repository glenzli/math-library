# 习题解答

## 第一章　只知道各层阈值的权重，怎样给整个函数计分

<div data-mb-solution="choquet-01-signed-two-points-answer" data-mb-for="choquet-01-signed-two-points">

**1.1** 对两点上的读数，积分是较小值加上两值之差乘较大读数所在单点的容量。对 $f$，较大读数在点 $2$，故 $C_\nu(f)=-2+6\cdot(3/4)=5/2$。对 $g$，较大读数在点 $1$，故 $C_\nu(g)=-2+6\cdot(1/3)=0$。$-f=(2,-4)$ 的较大读数也在点 $1$，故 $C_\nu(-f)=-4+6\cdot(1/3)=-2$。

</div>

<div data-mb-solution="choquet-01-identify-additivity-answer" data-mb-for="choquet-01-identify-additivity">

**1.2** 假设 $C_\nu$ 对所有函数可加，对不交的 $A,B\subseteq S$ 使用 $\mathbf1_A+\mathbf1_B=\mathbf1_{A\cup B}$，得

$$
\nu(A\cup B)=C_\nu(\mathbf1_{A\cup B})=C_\nu(\mathbf1_A)+C_\nu(\mathbf1_B)=\nu(A)+\nu(B).
$$

这就是容量的可加性。反过来，可加的归一化容量在有限空间上由构成总和一的单点权重给出。将 $\nu(\{f>t\})$ 按这些权重展开后积分，得到 $C_\nu(f)=\sum_{x\in S}\nu(\{x\})f(x)$，故对任意两函数可加。

</div>

<div data-mb-solution="choquet-01-minimum-maximum-answer" data-mb-for="choquet-01-minimum-maximum">

**1.3** 层集 $\{f>t\}$ 非空恰当 $t<\max_S f$，因此 $\nu_+(\{f>t\})=\mathbf1_{\{t<\max_S f\}}$。用任意合法下界 $m$ 代入定义，积分为 $\max_S f$。层集是全集恰当 $t<\min_S f$，所以同理 $C_{\nu_-}(f)=\min_S f$。对每个点都有 $f+g\le\max f+\max g$、$f+g\ge\min f+\min g$，取最大或最小分别得到

$$
C_{\nu_+}(f+g)\le C_{\nu_+}(f)+C_{\nu_+}(g),\qquad
C_{\nu_-}(f+g)\ge C_{\nu_-}(f)+C_{\nu_-}(g).
$$

等号分别在两函数有共同最大点或共同最小点时成立，反过来可从和函数的极值点推出两个极值都在那里取得。两点空间中取 $f=(1,0)$、$g=(0,1)$，和恒为一。此时最大值的右端为二，最小值的右端为零，所以两个方向都可以严格。

</div>

<div data-mb-solution="choquet-01-nested-scores-answer" data-mb-for="choquet-01-nested-scores">

**1.4** 按 $1,2,3$ 的顺序，两份读数都非降，所以它们共单调。两个尾集 $\{2,3\}$、$\{3\}$ 的容量分别是 $4/9$、$1/9$。于是

$$
C_\nu(f)=-1+2\cdot\tfrac49+2\cdot\tfrac19=\tfrac19,
\qquad C_\nu(g)=0+2\cdot\tfrac49+0\cdot\tfrac19=\tfrac89.
$$

两份读数相加得 $(-1,3,5)$，按同一尾集求和得 $C_\nu(f+g)=-1+4\cdot(4/9)+2\cdot(1/9)=1$，与前两值的和一致。

</div>

<div data-mb-solution="choquet-01-conjugate-capacity-answer" data-mb-for="choquet-01-conjugate-capacity">

**1.5** 若 $A\subseteq B$，则 $S\setminus B\subseteq S\setminus A$，故 $1-\nu(S\setminus A)\le1-\nu(S\setminus B)$。由 $\nu(S)=1$、$\nu(\varnothing)=0$ 得 $\bar\nu(\varnothing)=0$、$\bar\nu(S)=1$，所以 $\bar\nu$ 是归一化单调容量。选 $m\le\min f$ 和 $M\ge\max f$。把 $-f$ 的下界取为 $-M$，在阈值积分中令 $u=-t$，得到

$$
C_\nu(-f)=-M+\int_m^M\nu(\{f<u\})\,du.
$$

另一方面，$\bar\nu(\{f>u\})=1-\nu(\{f\le u\})$，故 $C_{\bar\nu}(f)=M-\int_m^M\nu(\{f\le u\})\,du$。两份实积分只在 $f$ 的有限多个取值阈值处可能不同，因此相等，所求反号关系成立。

</div>

## 第二章　容量对集合的连续性怎样变成积分的收敛

<div data-mb-solution="choquet-02-step-distortion-answer" data-mb-for="choquet-02-step-distortion">

**2.1** 分割中的每一片 Lebesgue 概率都为 $1/3$，所以诱导容量是 $\widetilde\nu(I)=(|I|/3)^2$。读数非降且两次增量均为一。层集依次由后两片、最后一片组成，积分为

$$
C_\nu(f)=0+1\cdot(2/3)^2+1\cdot(1/3)^2=5/9.
$$

</div>

<div data-mb-solution="choquet-02-negative-distortion-answer" data-mb-for="choquet-02-negative-distortion">

**2.2** 对 $f(x)=-x$ 取下界 $m=-1$。在 $-1<t<0$，事件 $\{-x>t\}=\{x<-t\}$ 的概率为 $-t$，在 $t\ge0$ 时为零。故

$$
C_{\nu_\gamma}(-x)=-1+\int_{-1}^0(-t)^\gamma\,dt=-1+\frac{1}{\gamma+1}=-\frac{\gamma}{\gamma+1}.
$$

正文算出 $C_{\nu_\gamma}(x)=1/(\gamma+1)$。因此 $C_{\nu_\gamma}(-x)=-C_{\nu_\gamma}(x)$ 恰当 $\gamma=1$ 时成立。

</div>

<div data-mb-solution="choquet-02-infinite-only-capacity-answer" data-mb-for="choquet-02-infinite-only-capacity">

**2.3** 无限集合的任何超集仍无限，所以 $\nu$ 单调。空集有限、全集无限，故 $\nu(\varnothing)=0$、$\nu(X)=1$。每个 $\{1,\ldots,n\}$ 有限，因此 $C_\nu(f_n)=\nu(\{1,\ldots,n\})=0$。它们递增并成全集，所以 $f_n\uparrow1$ 逐点成立，极限函数的积分为 $C_\nu(1)=1$。在这列递增有限集上，容量从下连续失败。

</div>

<div data-mb-solution="choquet-02-directed-approximation-answer" data-mb-for="choquet-02-directed-approximation">

**2.4** 每个 $F$ 是有限集，故 $C_\lambda(h_F)=\lambda(F)=0$，上确界仍为零。每个 $x\in[0,1]$ 都属于有限集 $\{x\}$，所以 $\sup_Fh_F=1$，积分为一。若只取 $F_1,F_2,\ldots$，令 $B_n=\bigcup_{j=1}^nF_j$。每个 $B_n$ 有限，$\mathbf1_{B_n}$ 的积分为零。由 Lebesgue 概率的从下连续，$\lambda(\bigcup_nB_n)=0$，而 $\sup_n\mathbf1_{B_n}=\mathbf1_{\bigcup_n B_n}$，故这次上确界的积分仍为零。

</div>

<div data-mb-solution="choquet-02-unbounded-distortion-answer" data-mb-for="choquet-02-unbounded-distortion">

**2.5** 对 $0\le t\le1$，阈值集合 $\{x:x^{-\alpha}>t\}$ 具有全概率。对 $t>1$，它是 $\{x:x<t^{-1/\alpha}\}$，概率为 $t^{-1/\alpha}$，容量为 $t^{-\gamma/\alpha}$。于是

$$
C_\nu(f)=1+\int_1^\infty t^{-\gamma/\alpha}\,dt
=\begin{cases}\displaystyle\frac{\gamma}{\gamma-\alpha},&\gamma>\alpha,\\+\infty,&0<\gamma\le\alpha.\end{cases}
$$

对 $f\wedge n$，只有 $t<n$ 的阈值保留原层集，因此当 $n\ge1$ 时，积分为 $1+\int_1^n t^{-\gamma/\alpha}\,dt$。随着 $n$ 增大，这些积分递增到上式，包含积分发散的情形。这也可由 $\nu$ 的从下连续和定理 2.2 得出。

</div>
