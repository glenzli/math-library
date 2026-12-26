# 第二章　两个实特征值怎样碰到一起再离开实轴

在带一个正方向和一个负方向的平面中，从两个坐标轴各取一个特征向量，再逐渐增加两个方向之间的耦合。两个实特征值会靠近，最后在同一个中性方向上相遇。耦合再增强时，它们进入复平面。本章先在整个 Kreĭn 空间上确定适用的伴随与谱对称性，再用一个二阶矩阵算清碰撞前、中、后的特征值和向量。这个模型还给出一个可直接检验的边界，解释何时普通 Hilbert 空间的实谱结论可以恢复。

## 2.1 给定基本分解，先确定伴随的定义域

沿用第一章的 $\mathcal K=H_+\oplus H_-$、基本 Hilbert 范数和 $[x,y]=\langle Jx,y\rangle$。设 $A:\mathcal K\to\mathcal K$ 是有界线性算子，定义在整个空间上。称使 $[Ax,y]=[x,A^\sharp y]$ 对所有 $x,y\in\mathcal K$ 成立的算子 $A^\sharp$ 为 $A$ 的 **$J$ 伴随**。若 $A=A^\sharp$，称 $A$ 为 **$J$ 自伴**。

**命题 2.1（伴随公式）。** 对上述有界算子，$A^\sharp$ 唯一存在，且

$$
A^\sharp=JA^*J,\qquad \|A^\sharp\|=\|A\|,\qquad (A^\sharp)^\sharp=A.
$$

对另一有界算子 $B$ 和 $\lambda\in\mathbb C$，有 $(AB)^\sharp=B^\sharp A^\sharp$ 和 $(A-\lambda I)^\sharp=A^\sharp-\bar\lambda I$。

**证明。** 由 $J$ 的 Hilbert 自伴性，$[Ax,y]=\langle Ax,Jy\rangle=\langle x,A^*Jy\rangle=[x,JA^*Jy]$，给出存在性。非退化性给出唯一性。左右乘 $J$ 保持算子范数，且 $\|A^*\|=\|A\|$，得到范数等式。再用 $J^*=J=J^{-1}$ 和 Hilbert 伴随的对合、乘积与共轭标量公式，得到剩下的结论。

定义域也可以直接从这一公式读出。若 $A$ 的定义域 $D(A)$ 在基本 Hilbert 范数下稠密，则 $y$ 属于 $D(A^\sharp)$ 当且仅当 $x\mapsto[Ax,y]$ 在以基本范数度量的 $D(A)$ 上有界。因为 $[Ax,y]=\langle Ax,Jy\rangle$，这恰好要求 $Jy\in D(A^*)$。稠密性和 Riesz 表示给出唯一的伴随值 $A^\sharp y=JA^*Jy$，所以 $D(A^\sharp)=J D(A^*)$。本章以下的谱与相似性结论均使用定义在整个空间上的有界算子。

## 2.2 谱的共轭对称与特征向量的正交关系

这里的谱 $\sigma(A)$ 由有界可逆性定义，即 $\lambda\in\sigma(A)$ 当且仅当 $A-\lambda I$ 没有定义在整个空间上的有界逆。

**定理 2.2（共轭谱与中性向量）。** 若 $A$ 有界且 $J$ 自伴，则 $\lambda\in\sigma(A)$ 当且仅当 $\bar\lambda\in\sigma(A)$。若 $Ax=\lambda x$、$Ay=\mu y$，则

$$
(\lambda-\bar\mu)[x,y]=0.
$$

特别地，若 $\lambda$ 非实，则它的特征空间在 $[\,,\,]$ 下全中性，即同一特征空间中任意两个向量的形式配对均为零。

**证明。** 若 $R=(A-\lambda I)^{-1}$ 是有界逆，对 $(A-\lambda I)R=R(A-\lambda I)=I$ 取 $J$ 伴随，得到 $R^\sharp$ 是 $A-\bar\lambda I$ 的有界逆。再交换两参数得到等价性。另一方面，$\lambda[x,y]=[Ax,y]=[x,Ay]=\bar\mu[x,y]$。令 $\mu=\lambda$ 非实即得全中性，包括 $y=x$ 的情形。

例如若 $A$ 有特征向量 $x$ 满足 $[x,x]>0$，把 $y=x$ 代入便知其特征值为实数。谱的整体对称性来自可逆性，公式中的正交关系则只需要实际给定的特征向量。

## 2.3 从两个实根到一对非实根

在 $\mathbb C^2$ 上取 $J=\operatorname{diag}(1,-1)$。由 $A=JA^*J$ 可逐项读出，所有 $J$ 自伴矩阵恰为

$$
A=\begin{pmatrix}a&b\\-\bar b&d\end{pmatrix},\qquad a,d\in\mathbb R,
$$

其特征多项式为 $(a-\lambda)(d-\lambda)+|b|^2$，判别式为 $(a-d)^2-4|b|^2$。对角差的绝对值给出两个方向分别产生的差异，非对角系数给出它们之间的耦合。

**例 2.3（相遇时丢失一个特征方向）。** 取

$$
A_t=\begin{pmatrix}1&t\\-t&-1\end{pmatrix},\qquad t\geq0 .
$$

直接相乘有 $A_t^2=(1-t^2)I$，行列式方程为 $\lambda^2=1-t^2$。在 $t=0$，标准基向量分别对应特征值 $1,-1$，且形式平方分别为 $1,-1$。当 $0<t<1$ 时，设 $r=\sqrt{1-t^2}$，记 $\lambda_+=r$、$\lambda_-=-r$。相应特征向量可取 $x_\pm=(1,(\lambda_\pm-1)/t)$，代回两行即验证。它们第二坐标的模平方分别为

$$
\frac{(1-r)^2}{t^2}=\frac{1-r}{1+r},\qquad
\frac{(1+r)^2}{t^2}=\frac{1+r}{1-r} .
$$

于是 $[x_+,x_+]>0$、$[x_-,x_-]<0$。当 $t\uparrow1$，两向量趋于 $(1,-1)$。在 $t=1$，$A_1^2=0$ 但 $A_1\ne0$，其零特征空间由这一条中性直线张成，因此不能对角化。若 $t>1$，两个特征值为 $\pm i\sqrt{t^2-1}$，各自的特征空间由定理 2.2 知为中性的。这个计算给出有界 $J$ 自伴算子出现非实谱的反例。

## 习题

<div data-mb-exercise="krein-02-01">

**2.1** 对 $J=\operatorname{diag}(1,-1)$，检验 $A=\begin{pmatrix}2&i\\i&-1\end{pmatrix}$ 是否 $J$ 自伴，求两个特征值，并判断各特征直线上非零向量的形式平方符号。

</div>

<div data-mb-exercise="krein-02-02">

**2.2** 对第 2.3 节的一般 $J$ 自伴矩阵，设判别式为零。证明若 $b\ne0$，重特征值的特征空间恰是一条中性直线。判断 $b=0$ 时的可对角化性。

</div>

<div data-mb-exercise="krein-02-03">

**2.3** 设 $A$ 有界 $J$ 自伴，且 $-i\notin\sigma(A)$。证明 $U=(A-iI)(A+iI)^{-1}$ 有界可逆，且 $[Ux,Uy]=[x,y]$。

</div>

<div data-mb-exercise="krein-02-04">

**2.4** 设有界 $J$ 自伴算子 $A$ 分别保持 $H_+$ 和 $H_-$。证明 $A$ 对基本 Hilbert 内积也自伴，且 $\sigma(A)\subseteq\mathbb R$。可从 $\langle (A-zI)x,x\rangle$ 的虚部出发，证明当 $z$ 非实数时 $A-zI$ 有有界逆。

</div>

<div data-mb-exercise="krein-02-05">

**2.5** 在有限维基本分解上，设 $L$ 对基本 Hilbert 内积自伴且正定，令 $A=JL$。证明 $A$ 是 $J$ 自伴，且与 Hilbert 自伴矩阵相似，从而可对角化且所有特征值为实数。对例 2.3 求 $L_t=JA_t$，判断它何时正定。

</div>
