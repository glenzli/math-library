# 第三十九章　有限双部态的条件熵：基重叠不等式怎样保留附加系统

上一章把两个正交基的概率熵联系起来。当所研究的有限维系统 $A$ 与另一个系统 $B$ 相关时，仅看 $A$ 的概率熵可能忽略 $B$ 所保留的条件信息。本章对有限双部密度矩阵建立条件版本的同一数学不等式。证明仍由相对熵的去相干单调性开始，但还需要一次正矩阵的对数保序。结果容许原双部条件熵为负，并明确解释这种情形与测量后经典标签条件熵的差别。

## 39.1　经典标签块与条件熵表达式

设 $\rho_{AB}$ 为有限维张量积 $\mathcal H_A\otimes\mathcal H_B$ 上的密度矩阵，$\rho_B=\operatorname{Tr}_A\rho_{AB}$。将基 $E$ 的去相干只作用于第一因子：
$$
 \sigma_{EB}=(\Delta_E\otimes I)(\rho_{AB})
    =\sum_i |e_i\rangle\langle e_i|\otimes \rho_i .
 \tag{39.1}
$$
这里 $\rho_i=(\langle e_i|\otimes I)\rho_{AB}(|e_i\rangle\otimes I)\ge0$ 是未归一化的条件块，满足 $\sum_i\rho_i=\rho_B$。令 $p_i=\operatorname{Tr}\rho_i$；当 $p_i>0$，定义 $\widehat\rho_i=\rho_i/p_i$，零概率项可以删去。

记
$$
 S(A|B)=S(\rho_{AB})-S(\rho_B),\qquad
 H(E|B)=S(\sigma_{EB})-S(\rho_B).
 \tag{39.2}
$$
第一式是原双部态的矩阵条件熵，第二式是去相干后的经典标签条件熵，都不等同于简单的经典联合概率差。然而对块态，谱是各块谱的合并，所以
$$
 S(\sigma_{EB})=H(p)+\sum_{i:p_i>0}p_iS(\widehat\rho_i),
 \qquad
 H(E|B)=H(p)-\chi,
 \tag{39.3}
$$
其中 $\chi=S(\rho_B)-\sum_i p_iS(\widehat\rho_i)$ 是混合熵缺口。根据定理34.3，$0\le\chi\le H(p)$，因而 $0\le H(E|B)\le H(p)$。这说明经典标签的条件熵不会为负，而原矩阵条件熵 $S(A|B)$ 却可能为负（稍后给具体纯态例子）。

## 39.2　对第一因子去相干的相对熵身份

令 $\mathcal D_E=\Delta_E\otimes I$，$\mathcal D_F=\Delta_F\otimes I$。它们均是有限酉共轭平均，由 (38.2) 把酉矩阵替换为 $U_k\otimes I$ 即得。所以第三十一、三十二章的联合凸性同样推出
$$
 D(\mathcal D_F R\|\mathcal D_F S)\le D(R\|S)
 \tag{39.4}
$$
对任意双部密度矩阵 $R,S$ 成立。

**引理 39.1（双部去相干熵身份）。**
$$
 D(\rho_{AB}\|\mathcal D_E\rho_{AB})
       =S(\sigma_{EB})-S(\rho_{AB})
       =H(E|B)-S(A|B).
 \tag{39.5}
$$

**证明。** 先核对支撑：取基投影 $\widetilde P_i=P_i\otimes I$。对任意向量 $v$，
$$
 \langle v,\rho_{AB}v\rangle
 =\left\|\sum_i\rho_{AB}^{1/2}\widetilde P_i v\right\|^2
 \le d_A\sum_i\|\rho_{AB}^{1/2}\widetilde P_i v\|^2
 =d_A\langle v,\mathcal D_E\rho_{AB}v\rangle,
$$
其中 $d_A=\dim\mathcal H_A$。所以 $\rho_{AB}\le d_A\mathcal D_E\rho_{AB}$，支撑包含成立。第二，$\log(\mathcal D_E\rho_{AB})$ 在它的支撑上具有相同的块对角结构。于是迹中只保留原矩阵的相同对角块，得到 $\operatorname{Tr}\rho_{AB}\log\sigma_{EB}=\operatorname{Tr}\sigma_{EB}\log\sigma_{EB}$。代入相对熵定义给第一等式；第二式只是 (39.2) 消掉 $S(\rho_B)$。证毕。

## 39.3　由正矩阵序给出条件不确定性下界

两组基 $E,F$ 都是第一因子上的正交归一基，仍令 $c=\max_{i,j}|\langle e_i,f_j\rangle|^2$。先对第一因子取 $E$ 基对角再取 $F$ 基对角，得到
$$
 \tau_{FB}=\mathcal D_F\mathcal D_E\rho_{AB}
 =\sum_j |f_j\rangle\langle f_j|\otimes
      \sum_i|\langle f_j,e_i\rangle|^2\rho_i
 \le cI_A\otimes\rho_B ,
 \tag{39.6}
$$
因为每个权重不超过 $c$，且各 $\rho_i$ 非负。

**定理 39.2（有限双部条件熵不确定性）。** 对任意这样的 $\rho_{AB}$，
$$
 H(E|B)+H(F|B)\ge -\log c+S(A|B).
 \tag{39.7}
$$

**证明。** 先由 (39.5) 和 (39.4)，令 $\sigma_{FB}=\mathcal D_F\rho_{AB}$，得到
$$
 H(E|B)-S(A|B)\ge D(\sigma_{FB}\|\tau_{FB}).
 \tag{39.8}
$$
左端有限，故右端的支撑包含成立。接下来应用矩阵对数保序：对正定矩阵 $0<A\le B$，$\log A\le\log B$；这一性质来自积分
$\log A=\int_0^\infty [(1+s)^{-1}I-(A+sI)^{-1}]ds$ 与正定求逆反序。对于 (39.6) 可能出现的奇异矩阵，先在两边同加 $\varepsilon I$（$\varepsilon>0$），得到
$$
 \operatorname{Tr}\sigma_{FB}\log(\tau_{FB}+\varepsilon I)
 \le
 \operatorname{Tr}\sigma_{FB}\log(cI_A\otimes\rho_B+\varepsilon I).
$$
左边因支撑包含可在 $\varepsilon\downarrow0$ 时取有限极限；又 $\tau_{FB}\le cI_A\otimes\rho_B$ 蕴涵 $\operatorname{supp}\tau_{FB}\subseteq\operatorname{supp}(I_A\otimes\rho_B)$，故右边也取有限极限。于是按 $\sigma_{FB}$ 的边缘 $\rho_B$，
$$
 \begin{aligned}
 D(\sigma_{FB}\|\tau_{FB})
 &\ge \operatorname{Tr}\sigma_{FB}\log\sigma_{FB}
      -\operatorname{Tr}\sigma_{FB}\log(cI_A\otimes\rho_B)\\
 &=-S(\sigma_{FB})-\log c-\operatorname{Tr}\rho_B\log\rho_B\\
 &=-H(F|B)-\log c .
 \end{aligned}
$$
第二行用 $c>0$、支撑内的 $\log(cI_A\otimes\rho_B)=(\log c)I+I_A\otimes\log\rho_B$ 与 $\operatorname{Tr}\sigma_{FB}=1$。将其与 (39.8) 合并并移项给 (39.7)。证毕。

与单部定理相比，下界多出的 $S(A|B)$ 并非一律非负，因为它取决于原联合矩阵，而经典标签条件熵 $H(E|B),H(F|B)$ 依然非负。这一差别来自在不同层次上取矩阵及其条件熵。

## 39.4　三个取等或退化情形

首先，若 $\rho_{AB}=\rho_A\otimes\rho_B$，由张量积熵可加性 $S(A|B)=S(\rho_A)$；去相干只作用 $A$，$H(E|B)=H(p)$、$H(F|B)=H(q)$。故 (39.7) 退化为上一章的 (38.6)，不增加任何新条件。

其次，设两个因子都是同维 $d$ 的空间，选择某组基 $E$ 与 $B$ 上对应正交基 $\{g_i\}$，取纯态向量
$$
 \Psi=d^{-1/2}\sum_{i=1}^d e_i\otimes g_i,\qquad
 \rho_{AB}=|\Psi\rangle\langle\Psi|.
$$
直接偏迹得 $\rho_B=I_B/d$，故 $S(A|B)=-\log d$。对任何 $A$ 上正交基 $F$，将其基向量写为 $f_j=\sum_i c_{ij}e_i$，投影到 $f_j$ 后 $B$ 上未归一化向量为 $d^{-1/2}\sum_i\overline{c_{ij}}g_i$，这些条件向量的归一化版本相互正交。每个标签概率为 $1/d$，条件块为秩一纯态乘 $1/d$；由 (39.3) 得 $S(\sigma_{FB})=\log d$，$H(F|B)=0$。同样 $H(E|B)=0$。若两基互无偏使 $c=1/d$，右边 $-\log c+S(A|B)=0$，两侧恰取等。

最后对同一正交基配对，考虑仅有经典相关的块态
$$
 \rho_{AB}=\sum_i p_i\,|e_i\rangle\langle e_i|\otimes|g_i\rangle\langle g_i|.
$$
它有 $S(\rho_{AB})=S(\rho_B)=H(p)$，故 $S(A|B)=0$，且 $H(E|B)=0$。若 $F$ 与 $E$ 互无偏，则 $\sigma_{FB}=I_A/d\otimes\rho_B$，所以 $H(F|B)=\log d$。同样是等号例，但其条件熵的构成与上一纯态例完全不同。于是不能仅由 $H(E|B)=0$ 一项就认定原双部态具有负条件熵。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 从块态 (39.1) 的特征值直接证明 (39.3)，并解释为什么零块不影响熵。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 若 $B$ 为一维平凡系统，核对 (39.7) 退化为 (38.6)。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 取二部两维纯态 $\Psi=(e_1\otimes g_1+e_2\otimes g_2)/\sqrt2$，当 $A$ 的基 $F$ 为 $(e_1\pm e_2)/\sqrt2$ 时，写出两个 $B$ 条件纯态，并求 $H(F|B),S(A|B)$。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 若 $\rho_{AB}$ 为本章最后一节的经典相关态，且 $F$ 与 $E$ 互无偏，直接由 (39.6) 的块结构求 $\sigma_{FB}$，核对相应条件熵。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 若对某个 $\rho_{AB}$ 与基对 $E,F$，$S(A|B)\ge0$，指出 (39.7) 对两个经典标签条件熵之和的下界。为什么这一步不能对任意双部纯态无条件使用？

</div>
