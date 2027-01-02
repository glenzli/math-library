# 第八十七章　Hilbert 子空间的交替投影与精确算子范数

设有两个闭线性子空间及相应的正交投影。两个投影的乘积一般不等于到交集的正交投影。本章证明 von Neumann 两子空间交替投影定理，并借助正自伴算子的谱表示及 Friedrichs 角得到精确的算子范数误差公式，以区分强收敛与算子范数收敛。

## 87.1 先扣去永远不会改变的部分

设 $H$ 是实或复 Hilbert 空间，$M,N\subset H$ 闭线性子空间，$P,Q$ 分别为它们的正交投影。令 $K=M\cap N$，$R=P_K$。因 $K$ 包含于两子空间，有

$$
PR=RP=QR=RQ=R.
$$

所以 $P,Q$ 都保持下列正交直和分解 $H=K\oplus K^\perp$，在 $K$ 上等于恒等算子。将它们限制到 $H_0=K^\perp$，记为 $P_0,Q_0$，其像分别是 $M_0=M\cap K^\perp$、$N_0=N\cap K^\perp$，二者交集为零。为考察 $(PQ)^n-R$，只需计算在 $H_0$ 上的限制 $(P_0Q_0)^n$；该差算子在 $K$ 上恒为零。

## 87.2 对称化之后可以用谱

先在整个 $H$ 定义 $A=PQP$，则该算子自伴，并且

$$
\langle Ax,x\rangle=\|QP x\|^2,\qquad 0\le A\le I.
$$

它的固定点空间恰为 $K$。若 $Ax=x$，则 $\|x\|^2=\|QP x\|^2\le\|Px\|^2\le\|x\|^2$；两个正交投影的收缩估计均取等，依次得 $Px=x$，再得 $Qx=x$。反之，交集中的每个向量均为其固定点。

由 [自伴谱表示](19_spectral_measures_and_bounded_borel_calculus.md)，$A$ 的谱包含于 $[0,1]$。对任意 $x$，幂函数 $\lambda^n$ 在该区间上收敛于 $\mathbf1_{\{1\}}(\lambda)$，且被一支配。谱测度下的平方积分支配收敛给 $A^n x\to R x$；这里谱点一对应的投影正是到 $\ker(I-A)=K$ 的投影。又对 $n\ge1$，

$$
(PQ)^n=A^{n-1}PQ.
$$

所以 $(PQ)^nx\to R P Q x=R x$。此即 von Neumann 两子空间交替投影定理的强收敛形式：该结论关于逐个向量的范数收敛，并不直接保证算子范数收敛。

## 87.3 Friedrichs 角读出最坏初始点的精确速度

定义

$$
c=\sup\{|\langle m,n\rangle|:m\in M_0,\ n\in N_0,\ \|m\|=\|n\|=1\}.
$$

若某个 $M_0,N_0$ 是零空间，约定 $c=0$。数 $0\le c\le1$ 称为 Friedrichs 角的余弦。根据内积与正交投影的关系，$c=\|P_0Q_0\|$：任一单位 $n\in N_0$ 在对应投影下的范数等于其与 $M_0$ 中单位向量内积模的上确界，而 $Q_0$ 为正交投影，范数不超过一。

令 $T=P_0Q_0$、$A_0=P_0 Q_0 P_0$。$TT^*=A_0$，故 $\|A_0\|=c^2$。对 $n\ge1$，$T^n=A_0^{n-1}T$，从而

$$
T^n(T^n)^*=A_0^{2n-1}.
$$

正自伴算子的幂范数恰为其算子范数的相应幂次，可由谱表示得到。故在全空间上成立精确的算子范数公式

$$
\|(PQ)^n-R\|=\|T^n\|=c^{\,2n-1},\qquad n\ge1.
$$

若 $c<1$，得到统一几何收敛；若 $c=1$，每个循环后的算子范数误差均为一，尽管所有固定初始点仍由上一节强收敛。若不剔除公共子空间 $K$ 而直接定义两个子空间的角度，非零公共向量会让余弦总为一，因而无法反映交替投影的实际收敛速率。因此 Friedrichs 角须使用 $M_0,N_0$ 而不是原始 $M,N$ 的原因。

## 87.4 两条直线能够看到每个指数

在 $\mathbb R^2$ 中，取 $M=\mathbb R e_1$、$N=\mathbb R v$，其中 $v=(\cos\theta,\sin\theta)$、$0<\theta\le\pi/2$。两直线的交集为零子空间，且 $PQ x=e_1\cos\theta\,\langle x,v\rangle$。每多施加一次算子即引入因子 $\cos^2\theta$，所以

$$
(PQ)^nx=e_1\cos^{2n-1}\theta\,\langle x,v\rangle.
$$

取初始单位向量 $v$ 即可达到算子范数。下一章将建立 Friedrichs 角余弦与子空间和的闭性之间的关系，并研究相应的残差误差估计。

## 87.5 习题

<div data-mb-exercise="ch87-ex01">

在 $\mathbb R^2$ 中取 $v=(3/5,4/5)$，$M=\mathbb R e_1$、$N=\mathbb R v$。写出 $P,Q$ 与 $PQ$ 的矩阵，给出第 $n$ 次交替投影的算子范数。

</div>

<div data-mb-exercise="ch87-ex02">

若 $M\subset N$，求 $PQ,QP,R$ 和 Friedrichs 余弦 $c$。说明直接采用原子空间 $M,N$ 而不剔除交集，为何不足以刻画收敛速率。

</div>

<div data-mb-exercise="ch87-ex03">

不使用谱定理，直接证明 $PQx=x$ 的所有固定点恰为 $M\cap N$。

</div>

<div data-mb-exercise="ch87-ex04">

利用 $QPx=(PQ)^*x$，证明按相反次序进行交替投影的算子 $(QP)^n$ 具有相同的算子范数误差。再证明它也强收敛于 $R$。

</div>

<div data-mb-exercise="ch87-ex05">

在二维例子中，当初值已经属于 $M$ 时，证明经过 $n$ 次循环后的范数缩小因子是 $\cos^{2n}\theta$。说明该结果为何与任意单位初始向量对应的最佳统一因子 $\cos^{2n-1}\theta$ 相容。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
