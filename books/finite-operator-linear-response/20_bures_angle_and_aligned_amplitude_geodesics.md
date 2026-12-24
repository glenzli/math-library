# 第二十章　从最优幅度对齐出发，怎样走出任意有限维状态的最短弧

第十八章的 Bures 距离是单位幅度之间最短的弦长，第十九章在单量子位中看到相应的路径长度却是半球上的弧长。这里不再利用只有二阶矩阵才具备的 Bloch 半球坐标，而直接在任意有限维的单位幅度球面上构造路径。关键是选择两个幅度不只让实内积最大，还使它们的矩阵交叉乘积为正半定；这样在途中取任何两点仍能保持最优对齐。

## 20.1 根保真度的角度距离

对有限维密度矩阵 $\rho,\omega$，沿用第十八章的根保真度 $f(\rho,\omega)$，定义
$$
 \vartheta(\rho,\omega)=\arccos f(\rho,\omega)\in[0,\pi/2].
 \tag{20.1}
$$
由 (18.1) 得 $d_{\rm B}(\rho,\omega)=2\sin(\vartheta(\rho,\omega)/2)$。将复矩阵空间视为实 Hilbert 空间，使用内积 $\langle A,B\rangle_{\mathbb R}=\operatorname{Re}\operatorname{Tr}(A^*B)$。对于单位幅度 $A,B$，球面角距离是 $\arccos\langle A,B\rangle_{\mathbb R}$。

**命题 20.1（角距离是度量）。** $\vartheta$ 等于从两态的幅度轨道中各取一个单位幅度时能取得的最小球面角距离，并满足三角不等式。

**证明。** 球面角距离是实内积的单调递减函数，所以最小角度对应最大实内积，而第十八章已将后者认出为 $f(\rho,\omega)$。球面角距离本身满足三角不等式：对三单位向量 $A,B,C$，设到中点向量 $B$ 的角为 $a,b$，若 $a+b\ge\pi$ 则直接成立；否则将 $A,C$ 各自沿 $B$ 分解，利用两正交分量的内积至少为其长度乘积的相反数，得
$$
 \langle A,C\rangle_{\mathbb R}\ge \cos a\cos b-\sin a\sin b=\cos(a+b).
$$
再取 $\arccos$ 便得该角度三角不等式。对三个状态，依第十八章对第一、第二态选择最优幅度，再为第二、第三态选另一对最优幅度；同乘一个右幺正使第二态的代表与第一对一致。三个幅度的球面角三角不等式，即给状态最小角距离的三角不等式。其余度量性质由 (20.1)、$d_{\rm B}$ 与 $\vartheta$ 的严格单调关系得到。

## 20.2 沿最优对齐幅度间的球面短弧

**定理 20.2（显式的恒速角测地线）。** 若 $\rho\ne\omega$，令 $\theta=\vartheta(\rho,\omega)>0$。可选择幅度 $W_0,W_1$，使 $W_0W_0^*=\rho$、$W_1W_1^*=\omega$ 且
$$
 W_0^*W_1\ge0,\qquad\operatorname{Tr}(W_0^*W_1)=\cos\theta .
$$
令 $0\le t\le1$，
$$
 W_t=\frac{\sin((1-t)\theta)}{\sin\theta}W_0+
      \frac{\sin(t\theta)}{\sin\theta}W_1,qquad \rho_t=W_tW_t^*.
 \tag{20.2}
$$
则 $\rho_t$ 为密度矩阵，且对任意 $s,t\in[0,1]$，
$$
 \vartheta(\rho_s,\rho_t)=|s-t|\theta .
 \tag{20.3}
$$

**证明。** 取 $W_0=\sqrt\rho$，并令 $\sqrt\rho\sqrt\omega=A\Sigma B^*$ 为奇异值分解。取 $W_1=\sqrt\omega BA^*$，则 $W_0^*W_1=A\Sigma A^*$ 正半定，迹为根保真度。这里即便两矩阵不是满秩，也可完成奇异向量的正交基而取完整幺正矩阵。

在上述实内积下，$W_0,W_1$ 是单位向量、内积为 $\cos\theta$。令 $V=(W_1-\cos\theta W_0)/\sin\theta$，则 $V$ 为单位且与 $W_0$ 正交，并可将 (20.2) 改写为 $W_t=\cos(t\theta)W_0+\sin(t\theta)V$。因此每个 $W_t$ 的 Hilbert–Schmidt 范数为一，$\rho_t$ 确为密度矩阵；实内积 $\langle W_s,W_t\rangle_{\mathbb R}=\cos((t-s)\theta)$。

更重要的是 (20.2) 中所有系数非负，而四个矩阵 $W_0^*W_0,W_1^*W_1,W_0^*W_1,W_1^*W_0$ 都正半定，后两者相等。因此任意 $W_s^*W_t$ 是正半定矩阵。由幅度表示 $W_s=\sqrt{\rho_s}U_s,W_t=\sqrt{\rho_t}U_t$，它与 $\sqrt{\rho_s}\sqrt{\rho_t}$ 具有相同奇异值，且自身正半定，故
$$
 f(\rho_s,\rho_t)=\|W_s^*W_t\|_1=\operatorname{Tr}(W_s^*W_t)
                   =\cos((s-t)\theta).
$$
这里 $\|\cdot\|_1$ 为迹范数（奇异值和）。取反余弦即得 (20.3)。若两端状态相同，取恒定路径即可。

## 20.3 弦长的路径长度与角距离

对一条状态连续路径，定义其 Bures 度量长度为对所有有限分割的相邻 Bures 距离和取上确界。

**推论 20.3（任意有限维中的最短路径长度）。** 连接两态的所有连续路径中，Bures 度量长度的下确界等于 $\vartheta(\rho,\omega)$，且由 (20.2) 实现。

**证明。** 对定理 20.2 的路径，每段角距离恰是该段参数长度乘 $\theta$。相应弦长为 $2\sin(|\Delta t|\theta/2)\le |\Delta t|\theta$，故任意分割的弦长和不超过 $\theta$；用均匀分割趋细，该和 $2N\sin(\theta/(2N))$ 趋于 $\theta$。因此这条路径的度量长度恰为 $\theta$。

反过来，任取一条连续路径。由于 $d_{\rm B}$ 与 $\vartheta$ 由连续且严格单调的关系连接，它也关于角距离连续，且在紧参数区间上一致连续。任给 $\epsilon>0$，当两个参数足够近时，角距离 $u$ 足够小，从而 $2\sin(u/2)\ge(1-\epsilon)u$。取足够细的分割，由角距离三角不等式，所有相邻角距离之和至少是端点角距离；所以相邻弦长之和至少为 $(1-\epsilon)\theta$。令 $\epsilon\downarrow0$，即得任意路径的长度下界。

若两端皆满秩，则 (20.2) 的中间幅度也满秩，因为 $W_t^*W_t$ 是上述正半定组合，且含至少一个正定平方项及其正系数。故全路径仍在满秩状态空间内，并可在那里与第十九章的局部 Bures 线元连接。但不同的最优对齐在奇异状态处可能给出不同最短路径，不可仅据存在性断言唯一。

## 20.4 习题

<div data-mb-exercise="ch20-ex01">

**20.1** 在三维取 $\rho=\operatorname{diag}(1,0,0)$、$\omega=\operatorname{diag}(0,1/2,1/2)$。用正平方根作为幅度，求角距离及 (20.2) 的中间状态。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 在二阶状态空间取互相正交的两个纯态。构造一条沿途为纯态的最短路径和一条沿途通常不是纯态的最短路径，从而说明角距离的最短路径不总唯一。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 对 $\rho=\operatorname{diag}(3/4,1/4)$、$\omega=\operatorname{diag}(1/4,3/4)$，求角距离、Bures 弦长及 (20.2) 的中点状态。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 若两个端点密度矩阵最小特征值都不小于 $m>0$，用 $W_t^*W_t$ 的分解证明 (20.2) 的中间态最小特征值至少为 $m$。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 设 $\theta>0$，在 (20.2) 的路径上取 $N$ 个等长参数区间。求 Bures 弦长之和并说明它为何严格小于角路径长度 $\theta$，但随 $N\to\infty$ 趋于该值。

</div>

[查看习题解答](SOLUTIONS.md#第二十章)
