# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** 以 $0,1,3,9$ 为第一项，分别列出与其他三项作差的结果：
$$
(12,10,4),\qquad (1,11,5),\qquad (3,2,7),\qquad (9,8,6).
$$
每个非零剩余类恰出现一次。点 $8,2$ 的有序差为 $6=9-3$，所以对应的平移量是 $8-9=2-3=12$（模 $13$）。区组为 $\{12,0,2,8\}$，唯一性由差 $6$ 的表示唯一得出。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** $E=\{2,4,5,6\}$，由命题 1.1，参数为 $(7,4,7-2\cdot3+1)=(7,4,2)$。差 $2$ 有两个表示 $(4,2),(6,4)$。取平移量 $2-4=5$、$2-6=3$（模 $7$），分别得到 $E+5=\{0,2,3,4\}$、$E+3=\{0,1,2,5\}$。这两个区组都含 $2,0$，定理 1.2 保证已经列全。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** $3\cdot2=1\cdot6$，满足式 (1.2)。但 $A$ 中差 $1$ 至少有 $(1,0)$、$(2,1)$ 两个表示，与 $\lambda=1$ 矛盾。在模 $8$ 下，$B=\{0,2,4,6\}$ 的偶数平移仍是 $B$，奇数平移则是 $\{1,3,5,7\}$，故只有两个不同平移。两偶数之差必为偶数，故 $N_B(1)=0$。加 $2$ 置换 $B$，由式 (1.1) 得 $N_B(2)=4$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** $2,-1$ 在模 $7$ 下都可逆，命题 1.1 保证乘它们保持参数。$2D=\{0,2,6\}=D+6$。另一方面，$-D=\{0,6,4\}$ 包含 $0$，所以若等于 $D+s$，只可能有 $s\in\{0,6,4\}$，这是 $0=d+s$ 的三个解。这三个平移子集分别为 $\{0,1,3\},\{0,2,6\},\{0,4,5\}$，都不等于 $-D$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 生成元“加 $3$”使编号 $i$ 的实际点为 $2+3i$，故实际点 $x$ 的编号为 $5(x-2)$，因为 $3\cdot5\equiv1\pmod7$。$D+4=\{4,5,0\}$，给出编号 $3,1,4$，所以恢复的差集为 $\{1,3,4\}$。按整数代表元从大到小作差，得 $3-1=2$、$4-1=3$、$4-3=1$。反向作差给出 $5,4,6$，所以每个非零差恰一次。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** 由 $\theta^3=\theta+1$、$\theta^4=\theta^2+\theta$ 得
$$
\theta^5=\theta^3+\theta^2=\theta^2+\theta+1,\qquad
\theta^6=\theta^3+\theta^2+\theta=\theta^2+1.
$$
$T$ 是 $K$-线性的，$T(\theta)=T(\theta^2)=0$，且 $T(1)=1$。所以 $\theta^3,\theta^5,\theta^6$ 的迹都为 $1$。差 $6-0=6$ 在 $D=\{1,2,4\}$ 中的唯一表示为 $1-2$，故平移量为 $6-1=0-2=5$（模 $7$），所求区组是 $D+5=\{6,0,2\}$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** 每个 $a\in K$ 满足 $a^3=a$，故 $a^3-a-1=-1\ne0$。无根的三次多项式不可约，商因此是域。由 $\beta^3=\beta+1$，得 $\beta^9=(\beta+1)^3=\beta+2$。从而
$$
\begin{aligned}
T(1)&=1+1+1=0,\\
T(\beta)&=\beta+(\beta+1)+(\beta+2)=0,\\
T(\beta^2)&=\beta^2+(\beta+1)^2+(\beta+2)^2=2.
\end{aligned}
$$
$1,\beta,\beta^2$ 构成 $K$-基，所以向量的迹为零恰好在 $\beta^2$ 的系数为零时成立，$\ker T$ 的一组基为 $1,\beta$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** 写 $x=x_0+x_1\beta+x_2\beta^2$，其中 $x_i\in K$。由题 2.2，$T(x)=2x_2$。又有 $\beta x=x_0\beta+x_1\beta^2+x_2(\beta+1)$，故 $T(\beta x)=2x_1$。两个等式同时成立恰在 $x_1=x_2=0$，共同核为 $K\cdot1$。其非零元素对应唯一陪集 $\bar1$。由于 $\bar x\in\bar\beta^{-1}C$ 等价于 $\bar\beta\bar x\in C$，得到 $C\cap\bar\beta^{-1}C=\{\bar1\}$。有序对 $(u,w)=(\bar1,\bar\beta)$ 的两个分量都在 $C$，且 $uw^{-1}=\bar\beta^{-1}$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** $\bar a=\bar\gamma^t$ 意味着 $a=k\gamma^t$，其中 $k\in K^\times$。因此 $T(a\gamma^i)=kT(\gamma^{t+i})$，为零恰当 $i+t\in D$，所以新差集为 $D-t$。用 $\bar\gamma^u$ 作编号生成元时，新编号 $i$ 对应原编号 $ui$。新差集为 $\{i:ui\in D\}=u^{-1}D$，其中 $u^{-1}$ 在模 $v$ 下取值。这两种重标记都由命题 1.1 保持差集参数。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** $v=4^2+4+1=21$，$k=4+1=5$，$\lambda=1$。每点在恰好 $5$ 条线中。线 $\ell$ 上的每个点还在 $4$ 条异于 $\ell$ 的线中，而其他线与 $\ell$ 都恰交一点。计数得到 $5\cdot4=20$ 条异于 $\ell$ 的线，每条只数一次。这与总数 $21$ 减去 $\ell$ 本身一致。

</div>
