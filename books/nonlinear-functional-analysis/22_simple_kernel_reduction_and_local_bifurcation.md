# 第二十二章　逆算子只漏掉一个方向时，能不能从这里长出新解

线性化有逆时，隐函数定理能在已知解附近继续追踪唯一的解。若逆恰好漏掉一个方向，直接套定理就会失败，但其余方向往往仍然可以先解掉。把真正卡住的一条方程单独留下来，就能判断失去可逆是否只是退化，还是确实有一条新的非零解从零解旁长出来。二维例题里，先解去第二个坐标后，第一式就成为振幅乘上一个可解出的残差。

## 22.1　将方程拆成值域内与值域外两部分

设 $X,Y$ 是实 Banach 空间，$F(\lambda,u)$ 是 $(0,0)$ 附近取值于 $Y$ 的 $C^r$ 映射，$r\ge2$，且对 $\lambda$ 近零有 $F(\lambda,0)=0$。记
$$
 L=D_uF(0,0).
$$
假定 $\ker L=\mathbb R\phi$，$\phi\ne0$，且 $\operatorname{ran}L$ 闭、余维为一。用一个在 $\phi$ 上取值为一的有界线性泛函，得到闭补空间 $X_1$ 使每个 $u$ 唯一写作 $u=s\phi+w$、$w\in X_1$。在 $Y$ 中取非零连续线性泛函 $\psi$，满足 $\ker\psi=\operatorname{ran}L$，选 $y_*$ 使 $\psi(y_*)=1$，则
$$
 P y=y-\psi(y)y_*
$$
是到 $\operatorname{ran}L$ 的有界投影。这些选取可从一维核、闭余维一值域及 Hahn–Banach 定理得到。

**引理 22.1（一个标量残差就够了）。** 在充分小的邻域中，方程 $P F(\lambda,s\phi+w)=0$ 对 $w\in X_1$ 有唯一小解 $w=W(\lambda,s)$，且 $W$ 为 $C^r$，$W(\lambda,0)=0$、$W_s(0,0)=0$。原方程的所有小解恰由
$$
 u=s\phi+W(\lambda,s),\qquad
 g(\lambda,s)=\psi F(\lambda,s\phi+W(\lambda,s))=0
\tag{22.1}
$$
给出。

**证明。** $L$ 限制到 $X_1$ 后是到 $\operatorname{ran}L$ 的连续双射。单射来自补空间与核的交只有零，满射来自 $L(s\phi+w)=Lw$。由有界逆定理，限制逆连续。式 $P F(\lambda,s\phi+w)$ 关于 $w$ 的基点导数恰是这个限制。以 $(\lambda,s)$ 为参数、$w$ 为未知量，应用[第十章定理 10.4](10_quantitative_banach_local_inverse.md)，得到 $C^r$ 解图 $W$。当 $s=0$ 时，$w=0$ 已解该方程，故由唯一性 $W(\lambda,0)=0$。在原点对 $s$ 求导给 $L W_s(0,0)=0$，而 $W_s$ 落在 $X_1$，只可能为零。最后，$PF=0$ 后 $F=\psi(F)y_*$，所以等式 (22.1) 等价于 $F=0$。

## 22.2　把始终存在的零解因子除掉

**定理 22.2（单核横截分岔）。** 在引理的条件下，若
$$
 \beta=\psi\bigl(D_{\lambda u}F(0,0)[\phi]\bigr)\ne0,
$$
则原点附近，除 $u=0$ 外的所有小解都落在一条 $C^{r-1}$ 曲线上：
$$
 \lambda=\Lambda(s),\qquad u=s\phi+W(\Lambda(s),s),\quad s\ne0,\qquad
 \Lambda(0)=0 .
$$
其参数斜率为
$$
 \Lambda'(0)=-\frac{\psi\bigl(D^2_{uu}F(0,0)[\phi,\phi]\bigr)}{2\beta}.
\tag{22.2}
$$

**证明。** 因 $g(\lambda,0)=0$，定义
$$
 h(\lambda,s)=\int_0^1 g_s(\lambda,ts)\,dt,\qquad g(\lambda,s)=s h(\lambda,s).
$$
积分给出穿过 $s=0$ 的 $C^{r-1}$ 延拓。由 $L\phi=LW_s(0,0)=0$，$h(0,0)=0$。由于 $W(\lambda,0)=0$，在 $s=0$ 时 $g_s=\psi D_uF(\lambda,0)[\phi+W_s(\lambda,0)]$。对此求 $\lambda$ 导数，再取原点，含 $W_s(0,0)$ 的项为零，含 $L W_{\lambda s}(0,0)$ 的项被 $\psi$ 消去，剩下 $h_\lambda(0,0)=\beta$。因此再次应用定理 10.4，把 $s$ 作参数、$\lambda$ 作未知量，唯一解出 $\lambda=\Lambda(s)$。当 $s\ne0$，它等价于 $g=0$。$s=0$ 时所有原方程的小解都已有 $u=0$。再对 $h$ 关于 $s$ 求导，有 $h_s(0,0)=g_{ss}(0,0)/2=\psi(D^2_{uu}F[\phi,\phi])/2$，最后一等式仍用到 $W_s(0,0)=0$ 与 $\psi L=0$。将它代入 $\beta\Lambda'(0)+h_s(0,0)=0$，得 (22.2)。

**例 22.3（掉秩本身不够）。** 标量方程 $F(\lambda,u)=u(\lambda^2+u^2)=0$ 在原点的线性化是零，核恰一维，然而在实数范围没有非零小解。将加号改为减号，会得到 $u=\lambda$ 与 $u=-\lambda$ 两条非零分支。这两种模型的横截量都为零；它们说明只数线性化的核维数，不能判断非线性解图。

## 习题

<div data-mb-exercise="ch22-ex01">

**习题 22.1。** 对 $F(\lambda,u)=\lambda u-u^2$，取 $\phi=1$，写出 $g,h$，计算横截量与分支斜率，并与直接因式分解比较。

</div>

<div data-mb-exercise="ch22-ex02">

**习题 22.2。** 对 $F(\lambda,(s,w))=(\lambda s+s^2+sw,\ w-s^2)$，求核、值域及一个投影 $P$，再求精确的值域解与非零分支，核对 (22.2)。

</div>

<div data-mb-exercise="ch22-ex03">

**习题 22.3。** 只用 $P F(\lambda,s\phi+W(\lambda,s))=0$ 与 $F(\lambda,0)=0$，证明 $W_\lambda(0,0)=W_s(0,0)=0$，并说明为什么不能漏掉一个 $s=0,w\ne0$ 的小解。

</div>

<div data-mb-exercise="ch22-ex04">

**习题 22.4。** 分别处理 $F_\pm(\lambda,u)=u(\lambda^2\pm u^2)$ 的完整局部零集。说明即使固定 $L$ 与 $\beta$ 也可能同时出现“没有非零分支”和“有两条非零分支”两种情况。

</div>

<div data-mb-exercise="ch22-ex05">

**习题 22.5。** 将横截条件改写成 $Y/\operatorname{ran}L$ 中的一条陈述，并证明它不取决于核向量的尺度、$\psi$ 的归一化和 $y_*$ 的选法。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
