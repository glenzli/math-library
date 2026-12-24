# 第十五章　从测量的概率差读出迹距离

两个密度矩阵的差未必是密度矩阵，却能直接告诉我们一次测量中有哪些结果变得更常见。问题在于，正负的变化不能盯着某一组坐标单看：换一个测量基，出现的概率向量也会改变。本章先找到允许的概率差的最大值和达到它的测量，再把这个量与上一章的纯化重叠作上下界比较。两端各有不同的等号情形，因而不能把迹距离直接当成保真度的另一种记号。

## 15.1　把正特征值装进同一个测量结果

同一有限维系统上，定义状态 $\rho,\sigma$ 的**迹距离**
$$
D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1.
$$
记 $X=\rho-\sigma$，将 $X$ 的谱分解中的正、负部分分别收进半正定算子 $X_+,X_-$，即 $X=X_+-X_-$，两部分支撑正交。由于 $\operatorname{tr}X=0$，有
$$
\operatorname{tr}X_+=\operatorname{tr}X_-=\tfrac12\|X\|_1.
$$
称 $0\le E\le I$ 的算子为**效应**；二结果测量 $\{E,I-E\}$ 的第一结果在状态 $\rho$ 下以概率 $\operatorname{tr}(E\rho)$ 出现。

**命题 15.1（迹距离的测量表达）。** 对任意两状态，
$$
D(\rho,\sigma)=\max_{0\le E\le I}\operatorname{tr}(EX)
=\max_{0\le E\le I}|\operatorname{tr}(EX)|.
$$
更一般地，设一组有限测量算子 $(E_j)$ 满足 $E_j\ge0$ 与 $\sum_j E_j=I$。写 $p_j=\operatorname{tr}(E_j\rho)$，$q_j=\operatorname{tr}(E_j\sigma)$，则两概率分布的总变差距离 $\tfrac12\sum_j|p_j-q_j|$ 至多为 $D(\rho,\sigma)$，且可由某个二结果测量达到。

**证明。** 由 $0\le E\le I$，有 $0\le\operatorname{tr}(EX_+)\le\operatorname{tr}X_+$，对 $X_-$ 同理，所以 $\operatorname{tr}(EX)\le\operatorname{tr}X_+$。取 $E$ 为 $X$ 的正谱子空间投影，恰好保留第一项并消掉第二项。取补效应 $I-E$ 会把 $\operatorname{tr}(EX)$ 换成其相反数，故加绝对值不改变最大值。对一般有限测量，选 $J_+=\{j:p_j>q_j\}$ 并合并这些结果。概率差的和为零，所以
$$
\tfrac12\sum_j|p_j-q_j|=\sum_{j\in J_+}(p_j-q_j)
=\operatorname{tr}\Big(\Big(\sum_{j\in J_+}E_j\Big)X\Big).
$$
括号内是一个效应，所以上界已经由前一步给出，等号也已由二结果测量构造。$\square$

例如取 $\rho=\operatorname{diag}(1/2,1/3,1/6)$、$\sigma=\operatorname{diag}(1/6,1/3,1/2)$，正谱方向只有第一个。观察第一坐标是否出现，概率分别是 $1/2,1/6$，其差 $1/3$ 已等于迹距离。观察第二坐标则完全分不出两状态；只给出一个测量的概率表，不足以确定最大变化量。

**推论 15.2（通道的非扩张性）。** 若 $\Phi$ 为有限维保迹完全正映射，则
$$
D\big(\Phi(\rho),\Phi(\sigma)\big)\le D(\rho,\sigma).
$$

**证明。** 给任一输出效应 $E$，用迹配对定义伴随 $\Phi^\ast$，有 $\operatorname{tr}(E\Phi(X))=\operatorname{tr}(\Phi^\ast(E)X)$。若 $H\ge0$，对任意输入向量 $u$，$\langle u,\Phi^\ast(H)u\rangle=\operatorname{tr}(H\Phi(|u\rangle\langle u|))\ge0$，所以 $\Phi^\ast$ 为正；保迹性给 $\Phi^\ast(I)=I$。因此 $\Phi^\ast(E)$ 是一个输入效应；代入命题 15.1 并取最大值，便得结论。$\square$

## 15.2　同一对状态的两把尺子

先看两个单位向量 $u,v$。矩阵 $Y=|u\rangle\langle u|-|v\rangle\langle v|$ 在至多二维的张成空间外为零，迹为零，而且
$$
\operatorname{tr}Y^2=2-2|\langle u,v\rangle|^2.
$$
若 $Y\ne0$，两个非零特征值因此为 $\pm\sqrt{1-|\langle u,v\rangle|^2}$；若 $Y=0$，同一个公式给零。故纯态之间恰有
$$
D(|u\rangle\langle u|,|v\rangle\langle v|)
=\sqrt{1-|\langle u,v\rangle|^2}.
$$

**定理 15.3（Fuchs–van de Graaf 不等式，保真度不平方）。** 对任意有限维状态，
$$
1-F(\rho,\sigma)\le D(\rho,\sigma)\le\sqrt{1-F(\rho,\sigma)^2}.
$$

**证明。** 先证上界。 在同一环境中选择达到上一章 Uhlmann 最大重叠的纯化 $\psi,\varphi$。由纯态公式，两纯化的迹距离为 $\sqrt{1-F(\rho,\sigma)^2}$；取偏迹是保迹完全正映射，其输出的迹距离不大于此数。

再证下界。 写 $A=\sqrt\rho$、$B=\sqrt\sigma$、$H=A-B$，取 $S=\operatorname{sign}(H)$，在 $H$ 的零特征空间上取零。于是 $S$ 自伴、$-I\le S\le I$，且 $SH=HS=|H|$。分解 $X=A^2-B^2=AH+HB$ 后，用迹的循环性得到
$$
\operatorname{tr}(SX)=\operatorname{tr}\big(|H|(A+B)\big).
$$
在 $H$ 的正交特征基中，第 $j$ 个对角项满足 $(A+B)_{jj}\ge |(A-B)_{jj}|=|H_{jj}|$，理由是 $A_{jj},B_{jj}$ 都非负。这给 $\operatorname{tr}(SX)\ge\operatorname{tr}(H^2)$。另一方面在 $X$ 的特征基中，$S$ 每个对角项的模至多一，故 $\operatorname{tr}(SX)\le\|X\|_1$。两边合起来，并用 $\operatorname{tr}(A^2)=\operatorname{tr}(B^2)=1$，得到
$$
D(\rho,\sigma)\ge\tfrac12\operatorname{tr}(H^2)
=1-\operatorname{tr}(AB)\ge1-\|AB\|_1=1-F(\rho,\sigma).
$$
最后的不等式来自 $|\operatorname{tr}(AB)|\le\|AB\|_1$：对 $AB$ 作奇异值分解，取迹后每个奇异值乘以两单位奇异向量的内积，模长不能增加。$\square$

纯态总达到上界。即使两态都是对角的，两界也都不能统一压紧：共用一块等权的支撑，而其余质量各占不同方向，可以达到下界；两个二元分布互换概率，则达到上界（练习 15.2）。特别地，$D=1$ 当且仅当 $F=0$，也就是两支撑正交；在这个端点之外，仅知道一个数，通常不能从它唯一算出另一个。标准的迹距离、保真度及其比较可对照 [John Watrous, *The Theory of Quantum Information*, §§3.1–3.2](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 两个单位向量 $u=(1,0)$、$v=(3,4i)/5$ 各给一个纯态。求 $F,D$。若两状态出现的机会各为一半，选一次二结果测量并按结果猜是哪一个，求最高正确概率并给出达到它的效应。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 对 $0\le a\le1$，计算 $\operatorname{diag}(1-a,a,0)$ 与 $\operatorname{diag}(1-a,0,a)$ 的 $F,D$，核实下界可以取等号。对 $0\le p\le1$，把 $\operatorname{diag}(p,1-p)$ 与 $\operatorname{diag}(1-p,p)$ 作同样的计算，核实上界可以取等号。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 记 $X=\rho-\sigma$，求出命题 15.1 中使 $\operatorname{tr}(EX)$ 取得最大值的所有效应。零特征空间上有多少自由？

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 在二阶矩阵中，把非对角元乘以 $t\in[0,1]$ 而保持对角元不变。把这项变换写成两种酉共轭的凸组合。对输入 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$、$|-\rangle=(|0\rangle-|1\rangle)/\sqrt2$ 的两纯态，计算变换后两状态的 $D,F$。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 两状态 $\rho,\sigma$ 分别以概率 $p,1-p$ 出现，并用效应 $E$ 的结果判为 $\rho$。令 $X=p\rho-(1-p)\sigma$，证明最高正确概率是 $\tfrac12(1+\|X\|_1)$。当 $\rho=\sigma$ 时，用此结果解释测量为何不提供额外信息。

</div>
