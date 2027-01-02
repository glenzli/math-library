# 第一百七十三章　Hermitian 特征值和的变分原理与谱迹凸性

一般矩阵的奇异值部分和可由两个独立正交标架之间的迹变分表示。对 Hermitian 矩阵的正交压缩，特征值允许为负，因此不能以奇异值替代有序特征值。本章建立 Hermitian 特征值和的变分公式，由此推导矩阵相加时的谱优序，并证明由标量凸函数定义的谱迹函数具有凸性。

## 173.1 正交压缩的迹变分公式

设 $A\in\mathbb C^{n\times n}$ 为 Hermitian 矩阵，其特征值按非增序为
$$
\lambda_1(A)\ge\cdots\ge\lambda_n(A).
$$
对 $1\le k\le n$，记 $S_k(A)=\sum_{i=1}^k\lambda_i(A)$。

**定理 173.1（Ky Fan 特征值和变分原理）。** 有
$$
S_k(A)=\max_{\substack{P\in\mathbb C^{n\times k}\\P^*P=I_k}}
\operatorname{tr}(P^*AP).
\tag{173.1}
$$
相应的最小值为 $\sum_{i=n-k+1}^n\lambda_i(A)$。

**证明。** 取 $A$ 的正交归一特征基 $(u_i)_{i=1}^n$，令 $\Pi=PP^*$ 为 $P$ 列空间上的正交投影。由谱分解及迹的循环换位，
$$
\operatorname{tr}(P^*AP)
=\operatorname{tr}(\Pi A)
=\sum_{i=1}^n\lambda_i(A)c_i,
\qquad
c_i=u_i^*\Pi u_i=\|P^*u_i\|^2.
$$
由正交投影性质，$0\le c_i\le1$，且 $\sum_i c_i=\operatorname{tr}\Pi=k$。设 $\lambda_i=\lambda_i(A)$。利用 $\sum_i c_i-k=0$，得到
$$
\begin{aligned}
\sum_i\lambda_i c_i-\sum_{i\le k}\lambda_i
&=\sum_{i\le k}(\lambda_i-\lambda_k)(c_i-1)
+\sum_{i>k}(\lambda_i-\lambda_k)c_i\\
&\le0.
\end{aligned}
$$
第一项每个乘积的因子分别非负与非正，第二项每个乘积的因子分别非正与非负，因此各项均不大于零。令 $P$ 的列为前 $k$ 个特征向量，便有 $P^*AP=\operatorname{diag}(\lambda_1,\ldots,\lambda_k)$，从而达到上界。最小值对 $-A$ 应用最大值公式即可，因为 $-A$ 的前 $k$ 个最大特征值为 $A$ 的后 $k$ 个最小特征值取负。$\square$

由上述各项非正的表达式，还可判定最大值的取等子空间：当 $\lambda_i>\lambda_k$ 时必须有 $c_i=1$，即 $u_i\in\operatorname{im}P$；当 $\lambda_i<\lambda_k$ 时必须有 $c_i=0$，即 $u_i\perp\operatorname{im}P$。这两个条件也充分，因为其余项的谱差为零。因此最大值的 $k$ 维子空间包含所有特征值严格大于 $\lambda_k$ 的特征子空间，并包含于所有特征值不小于 $\lambda_k$ 的特征子空间之和。即使某些 $\lambda_i$ 为负，证明仍然成立。证明按谱阈值 $\lambda_k$ 划分求和项，无需特征值非负。因而变分最大值可能为负数，与奇异值的 Ky Fan 范数不同。

## 173.2 Hermitian 加法的谱优序

**推论 173.2（Hermitian 矩阵和的谱优序）。** 对任意同阶 Hermitian 矩阵 $A,B$，
$$
\lambda(A+B)\preceq_{\mathrm{maj}}\lambda(A)+\lambda(B),
\tag{173.2}
$$
这里 $\lambda(\cdot)$ 表示按非增序排列的特征值向量，右端两向量逐项相加仍非增。

**证明。** 对任意合法标架 $P$，由定理173.1，
$$
\operatorname{tr}(P^*(A+B)P)
=\operatorname{tr}(P^*AP)+\operatorname{tr}(P^*BP)
\le S_k(A)+S_k(B).
$$
关于 $P$ 取最大值，得到 $S_k(A+B)\le S_k(A)+S_k(B)$，即每个前缀和不等式。对 $k=n$，$S_n(A)=\operatorname{tr}A$，由迹的线性性得等号。因此满足第25章通常优序的全部条件。$\square$

此外，$S_k$ 是 Hermitian 矩阵空间上的实值凸函数：对 $0\le t\le1$，考察 $tA+(1-t)B$ 的任意压缩迹，
$$
S_k(tA+(1-t)B)\le tS_k(A)+(1-t)S_k(B).
$$
特别地，$k=1$ 时得到最大特征值函数的凸性，对 $-A$ 应用最大特征值的凸性并取负号，则可得最小特征值函数的凹性。

## 173.3 谱迹函数的凸性与严格凸性

设 $\varphi:I\to\mathbb R$ 为定义于实区间 $I$ 的标量凸函数。对谱包含于 $I$ 的 Hermitian 矩阵 $A$，定义
$$
F_\varphi(A)=\operatorname{tr}(\varphi(A))
=\sum_{i=1}^n\varphi(\lambda_i(A)),
$$
其中 $\varphi(A)$ 由谱函数定义。矩阵 $\varphi(A)$ 本身未必在 Löwner 序意义下关于 $A$ 凸；本节只考察其标量迹。

**定理 173.3（谱迹函数的凸性与严格凸性）。** $F_\varphi$ 是 Hermitian 矩阵中谱包含于 $I$ 的凸域上的凸函数。若 $\varphi$ 严格凸，则 $F_\varphi$ 也严格凸。

**证明。** 设 $A,B$ 的谱均包含于 $I$，$0<t<1$，令 $C=tA+(1-t)B$。由 Hermitian 谱定理，任意单位向量的二次型 $x^*Ax$ 是 $A$ 的特征值的凸组合，故属于 $I$，$x^*Bx$ 亦然；它们的凸组合 $x^*Cx$ 也在 $I$。取 $C$ 的单位特征向量可知 $C$ 的谱包含于 $I$，所以该定义域为凸集。

令 $C$ 的一组正交归一特征基为 $(w_i)$，$A$ 的为 $(u_j)$，$B$ 的为 $(v_j)$。记
$$
a_i=w_i^*Aw_i,\qquad b_i=w_i^*Bw_i.
$$
于是 $\lambda_i(C)=t a_i+(1-t)b_i$（将 $w_i$ 按对应特征值编号）。使用标量凸性，
$$
\varphi(\lambda_i(C))\le t\varphi(a_i)+(1-t)\varphi(b_i).
$$
再由 $a_i=\sum_j|w_i^*u_j|^2\lambda_j(A)$，其中权重非负且和为1，Jensen 不等式给出
$$
\varphi(a_i)\le\sum_j|w_i^*u_j|^2\varphi(\lambda_j(A)).
$$
同理
$$
\varphi(b_i)\le\sum_j|w_i^*v_j|^2\varphi(\lambda_j(B)).
$$
将三个不等式依次代入并对 $i$ 求和，因为 $\sum_i|w_i^*u_j|^2=1$、$\sum_i|w_i^*v_j|^2=1$，得到
$$
F_\varphi(C)\le tF_\varphi(A)+(1-t)F_\varphi(B).
$$
端点 $t=0,1$ 显然取等，凸性成立。

若 $\varphi$ 严格凸且 $0<t<1$ 处取等，上述各 Jensen 不等式均须取等，因为各自的差均非负，且相应的权重 $t,1-t$ 都严格正。第一步的等号要求每个 $i$ 有 $a_i=b_i$。第二步取等意味着 $w_i$ 在 $A$ 的特征基展开中，非零系数所对应的特征值均相同，故 $Aw_i=a_iw_i$（允许该特征值有重数）；同理 $Bw_i=b_iw_i$。于是 $Aw_i=Bw_i$ 在一组基上成立，故 $A=B$。因此 $A\ne B$ 时为严格不等号。$\square$

若 $\varphi$ 凹或严格凹，对 $-\varphi$ 应用上面结论即可得到谱迹凹性或严格凹性。另一条凸性证明也可以从推论173.2 的优序关系及第25章 Karamata 不等式出发；上述特征基展开的 Jensen 证明还给出严格取等的矩阵条件。

## 173.4 Hermitian 正部迹的变分公式及单调性

对 Hermitian 矩阵 $A$，定义其正部 $A_+$ 的特征值为 $\max(\lambda_i(A),0)$，特征向量与 $A$ 相同。函数 $\varphi(s)=\max(s,0)$ 凸，所以由定理173.3得 $A\mapsto\operatorname{tr}(A_+)$ 为凸函数。

亦有如下变分公式：
$$
\operatorname{tr}(A_+)
=\max_{0\preceq Q\preceq I}\operatorname{tr}(QA).
\tag{173.3}
$$
证明是对 $A$ 的特征基 $(u_i)$ 展开迹。若 $0\preceq Q\preceq I$，则 $0\le q_i=u_i^*Qu_i\le1$。于是
$$
\operatorname{tr}(QA)=\sum_i\lambda_i(A)q_i
\le\sum_{\lambda_i(A)>0}\lambda_i(A).
$$
取 $Q$ 为 $A$ 的正特征值子空间上的正交投影，即达到上界。这一最大值表示还显示此函数关于 Löwner 序单调：若 $A\preceq B$，对于任意半正定 $Q$，由 $\operatorname{tr}(Q^{1/2}(B-A)Q^{1/2})\ge0$，得 $\operatorname{tr}(QA)\le\operatorname{tr}(QB)$，取最大值得正部迹的单调性。

正部迹的凸性和单调性是标量函数的性质，不能由此推出取正部的矩阵值运算保持 Löwner 序。

## 习题

<div data-mb-exercise="ch173-ex01">

**173.1** 设 $A=\operatorname{diag}(4,-1,-3)$，求所有合法的 $S_k(A)$，并给 $k=2$ 时的最大和最小压缩迹及达到它们的标架。

</div>

<div data-mb-exercise="ch173-ex02">

**173.2** 取 $A=\operatorname{diag}(4,0,0)$、$B=\operatorname{diag}(0,3,-1)$，逐项比较 $\lambda(A+B)$ 与 $\lambda(A)+\lambda(B)$ 的前缀和，验证普通优序条件。

</div>

<div data-mb-exercise="ch173-ex03">

**173.3** 对 Hermitian 矩阵 $A,B$ 和 $0<t<1$，直接展开证明 $\operatorname{tr}((tA+(1-t)B)^2)$ 的严格凸性，并比较与定理173.3 的结论。

</div>

<div data-mb-exercise="ch173-ex04">

**173.4** 对 $A=\operatorname{diag}(5,-2,0,3)$，计算 $\operatorname{tr}(A_+)$，并给出在 (173.3) 中达到最大值的半正定矩阵 $Q$。

</div>

<div data-mb-exercise="ch173-ex05">

**173.5** 若 $A,B$ 均 Hermitian 且 $A\preceq B$，证明任意允许的前 $k$ 项特征值和均满足 $S_k(A)\le S_k(B)$，无需逐个引用特征值极小极大公式。

</div>
