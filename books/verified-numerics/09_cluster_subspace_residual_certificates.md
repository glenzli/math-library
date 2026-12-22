# 第九章　几根方向贴得太近，怎样验证整个谱团

两个特征值接近甚至重合时，对应的单根特征向量可能随很小的扰动转动。若把这两个方向一起看，它们张成的平面却可能很稳定。与其逐列追问「这根向量准不准」，不如验证整个谱团的方向有没有漏到团外。这样既能给子空间误差，也能在团和外部有隔离时，把内部 Ritz 值按重数配回正确的一组特征值。

## 9.1 一个框架的残差

设 $A$ 是实对称 $n\times n$ 矩阵，$Q$ 有 $k$ 个正交归一的列，$1\le k<n$。记
$$
M=Q^{\mathsf T}AQ,\qquad R=AQ-QM=(I-QQ^{\mathsf T})AQ.
\tag{9.1}
$$
$M$ 的特征值叫 Ritz 值，$R$ 测量 $A$ 作用后漏出 $\operatorname{im}Q$ 的部分。若只提供了满列秩框架 $\widetilde Q$，可先用 Gram 矩阵 $G=\widetilde Q^{\mathsf T}\widetilde Q$ 的正定性得到 $Q=\widetilde QG^{-1/2}$；也可用等效 Cholesky 变换。不能把近似正交的输入当成已经精确满足 $Q^{\mathsf T}Q=I$，否则接下来的投影恒等式会失效。

## 9.2 用谱隔离把漏出量变成角度

**定理 9.1（子空间残差证书）。** 设一个已认证的目标谱团恰含 $k$ 个特征值（计重数），对应正交谱投影 $P$；设 $M$ 的谱与 $A$ 在 $\operatorname{im}(I-P)$ 上的谱之间的距离至少为 $\delta>0$。则
$$
\|(I-P)Q\|_{\mathrm F}\le \frac{\|R\|_{\mathrm F}}{\delta},
\qquad
\|QQ^{\mathsf T}-P\|_{\mathrm F}
\le \sqrt2\,\frac{\|R\|_{\mathrm F}}{\delta}.
\tag{9.2}
$$
这里 $\|\cdot\|_{\mathrm F}$ 是 Frobenius 范数，即全体元素平方和的平方根。

**证明。** 取外部空间的正交特征基组成 $Z$，写 $Z^{\mathsf T}A=TZ^{\mathsf T}$，其中 $T$ 对角。令 $X=Z^{\mathsf T}Q$，将 (9.1) 左乘 $Z^{\mathsf T}$，得 Sylvester 方程 $TX-XM=Z^{\mathsf T}R$。把 $M$ 用一个正交矩阵对角化，再将方程右乘该矩阵。每个元素的系数变为 $\lambda_i(T)-\mu_j(M)$，其绝对值不小于 $\delta$；平方求和得 $\|X\|_{\mathrm F}\le\|Z^{\mathsf T}R\|_{\mathrm F}/\delta\le\|R\|_{\mathrm F}/\delta$。这同时是 $(I-P)Q$ 的范数界。再用 $QQ^{\mathsf T}$ 和 $P$ 都是秩 $k$ 的正交投影，
$$
\|QQ^{\mathsf T}-P\|_{\mathrm F}^2
=2k-2\operatorname{tr}(Q^{\mathsf T}P Q)=2\|(I-P)Q\|_{\mathrm F}^2 ,
$$
完成第二项。

这里的隔离是「Ritz 值与目标之外的谱」的隔离，不需要团**内部**有正间隔。实践中可先用第八章的区间计数定位团的重数和外部谱界，然后单独验证所需的 $\delta$。若借到的外部界离得太远或太松，(9.2) 可能只是弱证书；不能把它误读为一份自动给出正确目标的算法。子空间角与残差界的经典来源是 [Davis 与 Kahan](https://doi.org/10.1137/0707001)。

## 9.3 配对整个谱团，而不是给每根向量起名字

**命题 9.2（二阶的 Ritz 值误差）。** 继续使用定理 9.1 的设定，记 $s=\|(I-P)Q\|_2$，其中 $\|\cdot\|_2$ 是 Euclidean 算子范数。若 $s<1$，则对目标团与 $M$ 的特征值都从小到大计重排序，得到的对应两项之差在绝对值上不超过
$$
3s^2\|A-\nu I\|_2 \qquad\text{对任意实数 }\nu .
\tag{9.3}
$$
尤其当 $\|R\|_{\mathrm F}/\delta<1$ 时，可在右端用这个可认证上界代替 $s$。

**证明。** 取目标空间的正交基 $U$，写 $Q=U Y+Z X$。由于 $Y^{\mathsf T}Y=I-X^{\mathsf T}X$，$s<1$ 确保 $Y$ 可逆。取极分解 $Y=VC$，$V$ 正交、$C=(I-X^{\mathsf T}X)^{1/2}$。因为两个空间都是 $A$ 的不变空间，对 $A-\nu I$ 的压缩可写成
$$
M-\nu I=C T_0 C+X^{\mathsf T}T_1 X,\qquad
T_0=V^{\mathsf T}U^{\mathsf T}(A-\nu I)UV,\quad
T_1=Z^{\mathsf T}(A-\nu I)Z .
$$
目标团减 $\nu$ 的谱就是 $T_0$ 的谱。此时 $\|C\|_2\le1$、$\|C-I\|_2=1-\sqrt{1-s^2}\le s^2$。将 $CT_0C-T_0=(C-I)T_0C+T_0(C-I)$ 拆开，它的范数至多为 $2s^2\|A-\nu I\|_2$，剩余的 $X^{\mathsf T}T_1 X$ 至多再加 $s^2\|A-\nu I\|_2$。对两个实对称矩阵应用最小最大值原理，按序特征值的差至多为它们之差的算子范数，故得 (9.3)。

这个证书配对的是有重数的值，不给近重根的一条基向量作单独认证。平移 $\nu$ 不改变误差，可用谱上下界的中点降低 $\|A-\nu I\|_2$ 的估计。若做浮点认证，需要为残差范数给可查的上界，并为 $\delta$ 给严格下界，不应直接把屏幕上的近似特征值差当作证书。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 对 $A=\operatorname{diag}(2,2,7)$，比较以 $e_1,e_2$ 为列的框架和以 $(e_1+e_2)/\sqrt2,(e_1-e_2)/\sqrt2$ 为列的框架。求 $M,R$ 和子空间投影；说明该证书辨认了什么而没辨认什么。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对 $A=\operatorname{diag}(1,1,10)$，取 $Q$ 的两列为 $e_1,(12e_2+5e_3)/13$，目标谱团是重根 $1$。求准确的 $\delta,\|R\|_{\mathrm F}$、$\|(I-P)Q\|_{\mathrm F}$；比较 (9.2) 的界。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对 $A=\operatorname{diag}(1,2,100)$，目标是前两个特征值，却给出 $Q=(e_1,e_3)$。检查 $R$，说明为何零残差不构成对所选目标团的证书。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 对 $A=\operatorname{diag}(1,3,9)$，给不正交框架 $\widetilde Q=(e_1+e_2,e_2)$。求 Gram 矩阵与 $\widetilde Q^{\mathsf T}A\widetilde Q$，通过广义小矩阵的行列式求正交化后的 Ritz 值。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 令 $A=\operatorname{diag}(0,\gamma)$，$\gamma>0$，以 $q=(\cos\theta,\sin\theta)^{\mathsf T}$ 逼近低端特征向量，$0<\theta<\pi/4$。求 Ritz 值 $\mu$、残差模与目标外间隔，并直接核对 $\mu=\|R\|_2^2/(\gamma-\mu)$。

</div>
