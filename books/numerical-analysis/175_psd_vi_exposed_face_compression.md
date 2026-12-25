# 第一百七十五章 已知暴露面时如何缩减半正定问题

第171–174章的中央路径和误差证书都用到了一个严格正定的仿射可行参考点。如果某条等式强迫矩阵的一个方向永久为零，整个可行集只能位于半正定锥的边界，寻找全尺寸的正定点就会永远失败。此时合适的数值模型通常是先识别所有可行矩阵共同的支撑空间，然后在较低维空间中恢复正定内部。这里的降维不同于截断小特征值：它是由可验证的线性证书推出的精确等价变换。

## 175.1 从非负内积认出共同零空间

设 $V=\mathbb S^n$，使 $C=\{X\succeq0:\mathcal B X=c\}$ 非空的线性等式算子为 $\mathcal B:V\to E$。如果能找到非零 $W\succeq0$，满足

$$
W=\mathcal B^*y,\qquad \langle y,c\rangle=0,
$$

那么对每个 $X\in C$ 都有 $\operatorname{tr}(WX)=\langle y,\mathcal BX\rangle=0$。由[第173章](173_psd_affine_vi_limit_multipliers_and_bounds.md)的半正定互补恒等式，$WX=0$。因此 $\operatorname{ran}X\subset\ker W$，且任何可行 $X$ 必定奇异。这个 $W$ 暴露了一个包含全体可行点的锥面，即所有半正定矩阵中与它的内积为0的子集。

取 $Q\in\mathbb R^{n\times r}$ 的列为 $\ker W$ 的一组标准正交基（$Q^TQ=I_r$）。若 $r\ge1$，所有满足 $WX=0$ 的半正定矩阵唯一表示为

$$
X=QZQ^T,\qquad Z=Q^TXQ\succeq0 .
$$

原因是正交投影 $P=QQ^T$ 满足 $PX=X$，又由对称性 $XP=X$，故 $X=PXP$；反方向用 $WQ=0$ 与二次型的非负性。压缩映射 $\iota:Z\mapsto QZQ^T$ 保存 Frobenius 内积：

$$
\langle\iota(Z_1),\iota(Z_2)\rangle
=\operatorname{tr}(Z_1Z_2).
$$

若 $r=0$，则 $W\succ0$，所有可行矩阵只可能是 $0$；非空假设给 $c=0$。这时无需继续调用低维障碍求解器。

## 175.2 方程、单调性和误差怎样一起降维

定义 $\mathcal B_Q Z=\mathcal B(QZQ^T)$，$F_Q(Z)=Q^TF(QZQ^T)Q$、$\beta_Q=Q^T\beta Q$。原 VI 在 $C$ 上的测试与压缩 VI 在 $C_Q=\{Z\succeq0:\mathcal B_QZ=c\}$ 上的测试相同，因为

$$
\langle F(QZQ^T)-\beta,Q(T-Z)Q^T\rangle
=\langle F_Q(Z)-\beta_Q,T-Z\rangle.
$$

若原场全局 $m$-强单调、$L$-Lipschitz，则压缩场仍满足相同的常数。强单调性由上面的内积恒等式与等距性得到；Lipschitz 性用 $\|Q^THQ\|_F\le\|H\|_F$，后者可通过把 $Q$ 补全为正交矩阵、比较全矩阵与左上角子块的平方和证明。原问题不需要是势函数的梯度。

即使原 $\mathcal B$ 满射，新 $\mathcal B_Q$ 也可能不满射。由于 $C_Q$ 非空，$c\in\operatorname{ran}\mathcal B_Q$。取 $T_E$ 的列为 $\operatorname{ran}\mathcal B_Q$ 的标准正交基，换成

$$
\widetilde{\mathcal B}=T_E^T\mathcal B_Q,\qquad \widetilde c=T_E^T c
$$

便得到到 $\mathbb R^{\dim\operatorname{ran}\mathcal B_Q}$ 的满射，且等式没有丢失：原残差属于该像空间，它的全部基坐标为0当且仅当自身为0。像空间维数为0时压缩问题没有等式。

**命题（面约化后的 VI 等价性）。** 上述非空性和共同零空间证书成立时，若 $r>0$，原、压缩 VI 的解经 $\iota$ 一一对应，任意两个压缩候选之间的 Frobenius 距离与相应原候选距离完全相等。若 $C_Q$ 含严格正定点，则第171–174章的中央路径及误差认证可在压缩坐标直接使用；把所得原始变量误差界原样恢复到原坐标即可。

**证明。** 可行集合一一对应，逐点测试的内积相等，因此两边正向和逆向的 VI 结论均成立。距离保存已由等距性建立。新场满足相同强单调、Lipschitz 常数；等式满射经前面的坐标删减保证，所以严格可行时确实满足这些章节的定理假设。证毕。

这里恢复的是原始变量及其误差界，不能直接把降维问题的乘子称为原满尺寸问题的补证书。举例取 $n=2$、$\mathcal BX=(X_{11},\operatorname{tr}X)^T$、$c=(0,1)^T$。唯一可行点是 $X_*=\operatorname{diag}(0,1)$。令 $F(X)=X+\begin{pmatrix}0&1\\1&0\end{pmatrix}$、$\beta=0$，则 $F$ 强单调且 Lipschitz 常数均为1。乘子项只能改变对角元，因而任何候选 $Y_*=F(X_*)+\mathcal B^*\lambda$ 的两个非对角元都为1，不能满足 $Y_*X_*=0$。原解存在却不存在这样的原补证书。压缩到 $Q=e_2$ 后却是严格可行的一维迹等式问题，存在合法的压缩证书。差异来自原严格可行假设的破坏，而非两个原始问题不等价。

## 175.3 不精确候选靠近暴露面的可证界

在数值计算中可能只知道 $X\succeq0$、$\operatorname{tr}(WX)\le\eta$，其中 $\eta\ge0$，而等式并不精确。设 $W$ 的最小正特征值为 $\mu>0$，则它在 $Q$ 的正交补上不小于 $\mu I$，因此有

$$
d=\operatorname{tr}((I-P)X)\le\eta/\mu.
$$

令 $T=\operatorname{tr}X\ge0$，补全正交基 $[Q,Q_\perp]$ 后把 $X$ 写成

$$
\begin{pmatrix}
A&B\\ B^T&D
\end{pmatrix},\quad
\operatorname{tr}D=d,\quad\operatorname{tr}A=T-d.
$$

由任意两个坐标组成的二阶主子矩阵非负，$|B_{ij}|^2\le A_{ii}D_{jj}$，故 $\|B\|_F^2\le(T-d)d$，另外 $\|D\|_F^2\le d^2$。删除正交补中的行列，得到

$$
\|X-PXP\|_F^2=2\|B\|_F^2+\|D\|_F^2\le2Td-d^2\le2T\eta/\mu .
$$

因此该距离至多 $\sqrt{2T\eta/\mu}$。当 $r=0$ 时也可直接用 $\|X\|_F\le\eta/\mu$。如果证书是 $W=\mathcal B^*y,\langle y,c\rangle=0$，则 $\eta$ 可由 $\|y\|\|\mathcal BX-c\|$ 上界。只有当 $W$ 是精确的线性暴露证书且 $X$ 确为半正定时，才可使用该结论；近似核方向及误判的正特征值下界不能直接视为精确证书。

## 习题

<div data-mb-exercise="ch175-ex01">

取 $n=3$、$\mathcal BX=(X_{11},\operatorname{tr}X)^T$、$c=(0,2)^T$，写出一个暴露证书、$Q$ 及删去冗余等式后的压缩问题，证明其有严格可行点。

</div>

<div data-mb-exercise="ch175-ex02">

对第一题，再设 $F(X)=X$、$\beta=0$，直接求压缩 VI 的唯一解并恢复原解，验证两者的 VI 条件。

</div>

<div data-mb-exercise="ch175-ex03">

证明 $\mathcal B_Q^*=Q^T\mathcal B^*(\cdot)Q$，并说明压缩等式的正交坐标变换如何改变伴随。通过第175.2节的二阶反例，明确说明压缩原乘子为何不必是有效的满尺寸补证书。

</div>

<div data-mb-exercise="ch175-ex04">

令 $W=\operatorname{diag}(1,0)$、$X=vv^T$、$v=(\sqrt a,\sqrt{1-a})^T$，其中 $0<a<1$。求 $X-PXP$ 的实际 Frobenius 范数平方，与第175.3节两个上界比较，并说明 $\eta^{1/2}$ 量级不能一般替换成 $O(\eta)$。

</div>

<div data-mb-exercise="ch175-ex05">

在第175.3节假设下，证明若直接压缩得到的 $Z=Q^TXQ$ 不满足压缩等式，则压缩残差范数至多 $\|\mathcal BX-c\|+\|\mathcal B\|\sqrt{2T\eta/\mu}$，其中 $\|\mathcal B\|$ 是 Frobenius 到 Euclidean 的算子范数。若已知压缩严格可行参考点，说明怎样调用第174章恢复可行性。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十五章)
