# 第三十八章　两组正交基的概率熵为何存在联合下界

矩阵相对熵的联合凸性已在第三十一章给出，关于半正定状态的支撑边界也在后续章节补充。本章将这些工具用于一个有限维纯数学问题：固定同一密度矩阵，在两组不同正交基下分别取对角元素，所得两个概率分布的 Shannon 熵能否同时很小？我们将用两组基向量的最大重叠构造一个适用于纯态及混合态的明确下界。

## 38.1　去相干映射与相对熵恒等式

设 $\mathcal H=\mathbb C^d$，$\rho$ 为密度矩阵，即 $\rho\ge0,\operatorname{Tr}\rho=1$。对于正交归一基 $E=(e_1,\dots,e_d)$，令 $P_i=|e_i\rangle\langle e_i|$，并定义
$$
 \Delta_E(A)=\sum_i P_iAP_i,\qquad
 p_i=\langle e_i,\rho e_i\rangle.
$$
该映射将矩阵保留为基 $E$ 下的对角矩阵，$\Delta_E\rho=\sum_i p_iP_i$。其 Von Neumann 熵 $S(A)=-\operatorname{Tr}A\log A$ 恰为 $H(p)=-\sum_i p_i\log p_i$，均使用自然对数和 $0\log0=0$。相对熵 $D(A\|B)=\operatorname{Tr}A(\log A-\log B)$ 在支撑包含时取有限值，否则按前文约定为 $+\infty$。

**引理 38.1（基下概率熵与相对熵的差值）。**
$$
 D(\rho\|\Delta_E\rho)=S(\Delta_E\rho)-S(\rho)=H(p)-S(\rho).
 \tag{38.1}
$$

**证明。** 若 $p_i=0$，则 $\|\rho^{1/2}e_i\|^2=p_i=0$，因此 $\rho e_i=0$，即 $\rho$ 的支撑包含于 $\Delta_E\rho$ 的支撑。在支撑上 $\log\Delta_E\rho$ 对角元素为 $\log p_i$，于是
$$
 \operatorname{Tr}\rho\log\Delta_E\rho
   =\sum_{i:p_i>0}p_i\log p_i
   =\operatorname{Tr}\Delta_E\rho\log\Delta_E\rho .
$$
代入相对熵定义即 (38.1)。证毕。

由相对熵非负性，$H(p)\ge S(\rho)$，所以单个基下的概率熵不会比原矩阵的谱熵更小。但这仍没有利用两组正交基之间的关系。

## 38.2　去相干怎样保持相对熵不增

对任意一组基 $F=(f_1,\dots,f_d)$，取 $\omega=e^{2\pi i/d}$，酉矩阵
$$
 U_k=\sum_{j=1}^d\omega^{jk}|f_j\rangle\langle f_j|,
 \qquad k=0,\dots,d-1 .
$$
直接将矩阵元平均，得
$$
 \Delta_F(A)=\frac1d\sum_{k=0}^{d-1}U_kAU_k^* .
 \tag{38.2}
$$
因为基 $F$ 中 $(i,j)$ 矩阵元在共轭后乘 $\omega^{(i-j)k}$，当 $i=j$ 平均为一，其他情况平均为零。

**引理 38.2（去相干相对熵单调性）。** 对任意密度矩阵 $A,B$，
$$
 D(\Delta_F A\|\Delta_F B)\le D(A\|B).
 \tag{38.3}
$$

**证明。** 由 (38.2)，将第三十一、三十二章的联合凸性应用于两个同时进行的有限酉平均，再用相对熵的酉共轭不变性：
$$
 D\left(\frac1d\sum_k U_kAU_k^*\ \middle\|\
        \frac1d\sum_k U_kBU_k^*\right)
 \le\frac1d\sum_k D(U_kAU_k^*\|U_kBU_k^*)=D(A\|B).
$$
对半正定矩阵，此结论使用第三十二章的扩展值联合凸性；若右侧无穷，不等式自动成立。证毕。

这里不要求矩阵与所选基的投影交换；非交换的部分正是有限酉平均所消去的项。对于相同输入，或两个输入都已在该基下对角时，可以直接看出 (38.3) 的等号。

## 38.3　最大重叠产生联合熵不等式

给定两个正交基 $E,F$，定义
$$
 c=\max_{i,j}|\langle e_i,f_j\rangle|^2 .
 \tag{38.4}
$$
由固定 $j$ 时 $\sum_i|\langle e_i,f_j\rangle|^2=1$，知 $1/d\le c\le1$。记 $q_j=\langle f_j,\rho f_j\rangle$ 为基 $F$ 的概率分布，而先取 $E$ 基对角、再进入 $F$ 基对角所得到的概率是
$$
 r_j=\langle f_j,\Delta_E\rho f_j\rangle
      =\sum_i p_i|\langle e_i,f_j\rangle|^2\le c .
 \tag{38.5}
$$

**定理 38.3（有限两基熵不确定性不等式）。** 对任意密度矩阵 $\rho$，
$$
 H(p)+H(q)\ge -\log c+S(\rho).
 \tag{38.6}
$$

**证明。** 由 (38.1)、(38.3)，
$$
 H(p)-S(\rho)=D(\rho\|\Delta_E\rho)
       \ge D(\Delta_F\rho\|\Delta_F\Delta_E\rho).
$$
右端为基 $F$ 的两个对角概率矩阵的相对熵，即经典 $D(q\|r)$。其支撑包含由左端有限及单调性得出，因此 $q_j>0$ 的位置都有 $r_j>0$。用 (38.5)，
$$
 D(q\|r)=\sum_{j:q_j>0}q_j\log q_j
         -\sum_{j:q_j>0}q_j\log r_j
       \ge -H(q)-\log c.
$$
结合上述两个不等式并移项即 (38.6)。证毕。

若状态为纯态，则 $S(\rho)=0$，得到两个测量概率熵的下界 $-\log c$；混合态的谱熵是额外的非负项。注意这里的 $c$ 定义为内积模的平方。若另一些记号采用最大内积模 $c_0=\max_{i,j}|\langle e_i,f_j\rangle|$，下界的第一项应写成 $-2\log c_0$，两种公式一致。

## 38.4　两组互无偏基与二阶例子

若两个基满足每个重叠平方均为 $1/d$，就称它们互无偏，此时 $c=1/d$，从而
$$
 H(p)+H(q)\ge\log d+S(\rho).
 \tag{38.7}
$$
例如标准基和离散 Fourier 基（元素为 $d^{-1/2}\omega^{ij}$）互无偏。若 $\rho$ 已在基 $E$ 下对角，则 $H(p)=S(\rho)$，并且任意 $j$ 有 $q_j=1/d$，故 (38.7) 取等。这包括基向量纯态，也包括任意在 $E$ 基下的概率混合；交换两个基得到另一批取等情形。一般重叠矩阵不具有常数列时，不能据此断言任意基对角态都取等。

对于 $d=2$，标准基与 $(e_1+e_2)/\sqrt2,(e_1-e_2)/\sqrt2$ 互无偏。令纯态向量 $\psi=\cos\alpha\,e_1+\sin\alpha\,e_2$，两组概率分别为
$$
 (\cos^2\alpha,\sin^2\alpha),\qquad
 ((1+\sin2\alpha)/2,(1-\sin2\alpha)/2).
$$
若 $\alpha=0$，第一组熵为零、第二组熵为 $\log2$；若 $\alpha=\pi/4$，两者角色交换。这展示了即使原状态没有谱熵，两组不同基下的概率不确定性仍无法同时取零。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 证明 (38.2) 中的有限酉平均在基 $F$ 下逐矩阵元等于保留对角项的操作，并说明为什么无需假定 $A$ 自伴。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 若两组基相同，求 $c$ 并说明 (38.6) 的含义。若 $\rho$ 为该基的一个向量对应的纯态，检查是否取等。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 证明 $c\ge1/d$，并说明何时等号成立。若 $c=1/d$，在 $E$ 基下对角的任意密度矩阵是否使 (38.6) 取等？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 两个互无偏基在 $d=3$ 的空间中，取 $\rho=\operatorname{diag}(1/2,1/3,1/6)$（基 $E$）。求两基概率与熵和，并核对 (38.7)。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 在 $d=2$ 空间取基 $F=(\cos\theta e_1+\sin\theta e_2,-\sin\theta e_1+\cos\theta e_2)$，$0\le\theta\le\pi/4$。计算 $c$，写出纯态两基熵的共同下界。

</div>
