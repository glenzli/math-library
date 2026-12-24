# 第二十三章　迹距离与根保真度的两条锐界：测量读数和二阶矩阵等号

上一章给出了根保真度的正矩阵变分式和可检查的分块证书。另一种描述两个密度矩阵差异大小的方法是直接取它们的迹范数差。两种量虽然均可表示成测量概率的比较，却对应不同的矩阵最优化：一个取所有测量的最大概率差，一个取最小平方根重叠。本章证明这两种表示及其间的两条锐不等式；在二阶矩阵中，借助 Bloch 球坐标还可以完全读出其中上界的等号条件。内容仅为有限维正矩阵、范数和概率的数学关系。

## 23.1　Hermitian 差矩阵的谱正负部分

设 $\rho,\omega$ 为同阶密度矩阵，即正半定且迹为一。定义迹距离
$$
 D(\rho,\omega)=\tfrac12\|\rho-\omega\|_1 .
$$
写 $A=\rho-\omega$，它是 Hermitian 矩阵且迹为零。由谱分解，将所有正特征值保留得到 $A_+$，将负特征值的相反数保留得到 $A_-$，于是 $A=A_+-A_-$，$A_\pm\succeq0$、其支撑正交。又有
$$
 \operatorname{Tr}A_+=\operatorname{Tr}A_-=
                 \tfrac12\|A\|_1=D(\rho,\omega).
$$

**命题 23.1（迹距离的效应最大化）。** 在所有 Hermitian 矩阵 $0\preceq E\preceq I$ 中，
$$
 D(\rho,\omega)=\max_{0\preceq E\preceq I}
                             \operatorname{Tr}(E(\rho-\omega)).
 \tag{23.1}
$$
取 $A_+$ 的谱支撑正交投影 $E=P_+$ 即达到。

**证明。** 由于 $E\succeq0$，$\operatorname{Tr}(EA_-)\ge0$；又 $I-E\succeq0$，有 $\operatorname{Tr}((I-E)A_+)\ge0$。所以
$$
 \operatorname{Tr}(EA)\le\operatorname{Tr}(EA_+)\le\operatorname{Tr}A_+ .
$$
取 $E=P_+$ 时，$E$ 在 $A_+$ 支撑上为恒等而在 $A_-$ 支撑上为零，两个界均取等。若 $A=0$，所有 $E$ 均取等，此结论仍成立。

把一次有限测量仅视为一族正矩阵 $E_i\succeq0,\sum_i E_i=I$（POVM），对状态 $\rho$ 的各项读数概率为 $p_i=\operatorname{Tr}(E_i\rho)$，对 $\omega$ 则为 $q_i=\operatorname{Tr}(E_i\omega)$。这些数均为非负，且和为一。

**推论 23.2（最大经典概率差）。** 对所有这样的有限测量，
$$
 D(\rho,\omega)=\max_{\{E_i\}}\frac12\sum_i|p_i-q_i|.
 \tag{23.2}
$$
若 $\Phi$ 是任意正且保迹的线性矩阵映射，则 $D(\Phi(\rho),\Phi(\omega))\le D(\rho,\omega)$。

**证明。** 每项 $|\operatorname{Tr}(E_iA)|\le\operatorname{Tr}(E_iA_+)+\operatorname{Tr}(E_iA_-)$，由 $\sum_iE_i=I$ 得半和不超过 $D$。二元投影测量 $\{P_+,I-P_+\}$ 的概率差为 $(D,-D)$，精确达到最大值。对于 $\Phi$，由输入正负谱分解及正、保迹性，$\Phi(A_\pm)$ 都为正半定，迹仍各为 $D$。迹范数的三角不等式给
$$
 \tfrac12\|\Phi(A)\|_1
 \le\tfrac12(\|\Phi(A_+)\|_1+\|\Phi(A_-)\|_1)
 =D .
$$
正矩阵迹范数等于迹，故最后等式成立。这个迹距离的单调性不需要 $\Phi$ 完全正；当然上一章的 Kraus 映射满足更强的条件。

## 23.2　最小经典平方根重叠给出根保真度

记同一次测量的经典平方根重叠为 $f_{\rm cl}(p,q)=\sum_i\sqrt{p_iq_i}$。对有限维密度矩阵，有以下与最大距离公式类似却方向相反的刻画。

**定理 23.3（测量与根保真度）。**
$$
 f(\rho,\omega)
   =\min_{\{E_i\}}\sum_i
          \sqrt{\operatorname{Tr}(E_i\rho)\operatorname{Tr}(E_i\omega)}.
 \tag{23.3}
$$
一个秩一正交投影测量就能达到最小值；若两态正定，可取式 (22.4) 的最优矩阵 $M$ 的任意正交归一特征基。

**证明。** 取最佳幅度对齐 $A,B$ 使 $AA^*=\rho,BB^*=\omega,\operatorname{Re}\operatorname{Tr}A^*B=f$。对任意有限测量，利用矩阵 Frobenius 内积的 Cauchy–Schwarz 不等式
$$
 \operatorname{Re}\operatorname{Tr}A^*E_i B
       \le\|E_i^{1/2}A\|_{\rm F}\|E_i^{1/2}B\|_{\rm F}
       =\sqrt{p_iq_i}.
$$
各项加和，由 $\sum_i E_i=I$ 得所有测量值均不小于 $f$。如果 $\rho,\omega$ 均正定，按 (22.4) 有 $M>0,M\rho M=\omega$。设 $M$ 的单位特征向量为 $e_i$，特征值 $\mu_i>0$，令 $E_i=e_ie_i^*$。则读数满足
$$
 p_i=e_i^*\rho e_i,\qquad
 q_i=e_i^*M\rho Me_i=\mu_i^2p_i.
$$
故 $\sum_i\sqrt{p_iq_i}=\sum_i\mu_i p_i=\operatorname{Tr}(M\rho)=f(\rho,\omega)$，达到最小。根保真度的这一测量表示与特征基构造可参看 Fuchs 与 Caves 的原始论文 [Mathematical techniques for quantum communication theory](https://arxiv.org/abs/quant-ph/9604001)，本章仅使用其中的矩阵与概率数学结论。

若有奇异态，令 $\rho_\epsilon=(\rho+\epsilon I)/(1+d\epsilon)$、$\omega_\epsilon=(\omega+\epsilon I)/(1+d\epsilon)$，均为正定密度矩阵。对每个 $\epsilon>0$ 取正交极小测量基，视为幺正矩阵的列；固定一个趋零序列 $\epsilon_j$，由有限维幺正群紧性可以抽出收敛子列，其极限列仍为正交归一基。沿该子列，各读数概率与平方根重叠和连续趋于极限测量在原两态上的值；另一方面 $f(\rho_{\epsilon_j},\omega_{\epsilon_j})\to f(\rho,\omega)$，由第22章的连续性结论。因此极限测量恰达到原问题下界。即使式 (22.3) 的正定变分问题在奇异状态下最小矩阵不达到，这里的测量最小值仍然可以达到；因为所取正交基的空间紧，而正定矩阵空间不是紧的。

## 23.3　两条经典不等式与测量极值合并

对任意有限概率向量 $p,q$，记
$$
 d_{\rm cl}=\tfrac12\sum_i|p_i-q_i|,\qquad
 f_{\rm cl}=\sum_i\sqrt{p_iq_i}.
$$
首先 $\sqrt{p_iq_i}\ge\min(p_i,q_i)$，而 $\sum_i\min(p_i,q_i)=1-d_{\rm cl}$，故 $1-f_{\rm cl}\le d_{\rm cl}$。再把概率差拆成平方根的积：
$$
 \begin{aligned}
 2d_{\rm cl}
  &=\sum_i|\sqrt{p_i}-\sqrt{q_i}|(\sqrt{p_i}+\sqrt{q_i})\\
  &\le\sqrt{\sum_i(\sqrt{p_i}-\sqrt{q_i})^2}
             \sqrt{\sum_i(\sqrt{p_i}+\sqrt{q_i})^2}
    =2\sqrt{1-f_{\rm cl}^2}.
 \end{aligned}
$$
此即经典上界。

**定理 23.4（迹距离与根保真度的 Fuchs–van de Graaf 不等式）。**
$$
 1-f(\rho,\omega)\ \le D(\rho,\omega)\
                      \le\sqrt{1-f(\rho,\omega)^2}.
 \tag{23.4}
$$
两个界都不能一致改进。

**证明。** 为得左界，取定理 23.3 中实现最小平方根重叠的投影测量。对其读数 $p,q$，有 $f_{\rm cl}=f$。经典左界给 $1-f=1-f_{\rm cl}\le d_{\rm cl}$，而式 (23.2) 保证 $d_{\rm cl}\le D$，得到左边。

为得右界，取 (23.2) 中实现最大经典概率差的测量，所以 $d_{\rm cl}=D$。经典右界给 $D\le\sqrt{1-f_{\rm cl}^2}$。又由 (23.3) 有 $f_{\rm cl}\ge f\ge0$，两者至多一，所以平方并从一减去后得 $\sqrt{1-f_{\rm cl}^2}\le\sqrt{1-f^2}$，完成证明。

取经典对角态 $\rho=\operatorname{diag}(a,1-a,0)$、$\omega=\operatorname{diag}(a,0,1-a)$，$0\le a\le1$。计算得 $f=a,D=1-a$，因此左界每个 $f$ 值都可达到。对两个纯态投影 $\rho=|\psi\rangle\langle\psi|,\omega=|\varphi\rangle\langle\varphi|$，$\|\psi\|=\|\varphi\|=1$，有 $f=|\langle\psi,\varphi\rangle|$。若投影不等，其差秩最多二且迹为零，因此仅可能有两个非零特征值 $\lambda,-\lambda$；平方迹
$$
 \operatorname{Tr}(\rho-\omega)^2=2-2|\langle\psi,\varphi\rangle|^2
$$
故 $\lambda=\sqrt{1-f^2}$（取非负代表），$D=\lambda$。若投影相等，差为零，同一式成立。二维纯态的重叠幅度可在零与一之间任取，故右界每个 $f$ 值也可达到。

注意若两界被写成矩阵 Frobenius 范数差或平方保真度而不换符号，所得不等式一般不再相同。这里 $D$ 含明确的 $1/2$ 因子，$f$ 为根保真度而非平方保真度。

## 23.4　二阶密度矩阵的完全显式等号判别

取二阶 Pauli 矩阵 $\sigma_1,\sigma_2,\sigma_3$，满足 $\operatorname{Tr}\sigma_i=0$、$\operatorname{Tr}(\sigma_i\sigma_j)=2\delta_{ij}$，且 $(r\cdot\sigma)^2=\|r\|^2I$。Bloch 向量表示为
$$
 \rho=(I+r\cdot\sigma)/2,\qquad
 \omega=(I+s\cdot\sigma)/2,\qquad
 r,s\in\mathbb R^3,\quad\|r\|,\|s\|\le1 .
$$
这些向量的长度决定状态的特征值 $\frac12(1\pm\|r\|)$，所以长度一是纯态，零向量给 $I/2$。

**定理 23.5（二阶公式与右界的等号）。** 在上述记号下，
$$
 \begin{aligned}
 D(\rho,\omega)&=\tfrac12\|r-s\|,\\
 f(\rho,\omega)^2
 &=\tfrac12\left(1+r\cdot s+
                  \sqrt{1-\|r\|^2}\sqrt{1-\|s\|^2}\right),\\
 1-f^2-D^2
 &=\tfrac14\left(\sqrt{1-\|r\|^2}
                   -\sqrt{1-\|s\|^2}\right)^2 .
 \end{aligned}
 \tag{23.5}
$$
因此式 (23.4) 的右界取等当且仅当 $\|r\|=\|s\|$，不必两态都是纯态。

**证明。** Hermitian 矩阵 $\rho-\omega=(r-s)\cdot\sigma/2$ 迹为零，其平方为 $\|r-s\|^2 I/4$，故特征值为 $\pm\|r-s\|/2$（零差时均为零）；迹范数给第一式。令 $\alpha,\beta$ 是正半定矩阵 $C=\sqrt\rho\,\omega\sqrt\rho$ 的两个特征值，包括可能的零。依据根保真度定义，
$$
 f^2=(\sqrt\alpha+\sqrt\beta)^2
       =\operatorname{Tr}C+2\sqrt{\det C}
       =\operatorname{Tr}(\rho\omega)+2\sqrt{\det\rho\det\omega}.
$$
由 Pauli 矩阵的迹关系，$\operatorname{Tr}(\rho\omega)=(1+r\cdot s)/2$；由状态特征值的乘积，$\det\rho=(1-\|r\|^2)/4$，另一态类似。代入即为第二式。最后把 $D^2=(\|r\|^2+\|s\|^2-2r\cdot s)/4$ 和 $f^2$ 代入 $1-f^2-D^2$，化简得第三式。两边的平方根皆非负，所以 $D=\sqrt{1-f^2}$ 等价于第三式为零，也就是 Bloch 向量长度相同。

例如设 $r=(a,0,0),s=(0,a,0)$ 且 $0<a<1$，两矩阵通常不交换且都是混合态。但它们的 Bloch 向量等长，因此有 $D=a/\sqrt2$、$f^2=1-a^2/2$，右界严格取等。这说明“纯态取等”虽然是正确的充分条件，却不是二阶全体矩阵的必要条件。

## 习题

<div data-mb-exercise="ch23-ex01">

取 $\rho=\operatorname{diag}(2,1)/3$、$\omega=\begin{pmatrix}9&6\\6&6\end{pmatrix}/15$。利用上一章例题的正定矩阵 $M_0=\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 构造满足 $M\rho M=\omega$ 的 $M$ 及根保真度最小的正交投影测量，算出两态的测量概率及其平方根重叠。

</div>

<div data-mb-exercise="ch23-ex02">

两个二阶纯态分别由 $\psi=(1,0)^\mathsf T,\varphi=(3/5,4/5)^\mathsf T$ 给出。直接写出各自的密度矩阵、差矩阵的两个特征值，并求 $D,f$ 核对上界取等。

</div>

<div data-mb-exercise="ch23-ex03">

取三阶对角态 $\rho=(1/4,3/4,0)$、$\omega=(1/4,0,3/4)$（只注明对角元）。求 $D,f$ 以及 (23.4) 两边的数值，判断哪侧取等。

</div>

<div data-mb-exercise="ch23-ex04">

二阶 Bloch 向量取 $r=(1/2,0,0),s=(0,1/2,0)$。计算 $D,f$；直接用 Pauli 交换子核对两态不交换，但仍达到右界。

</div>

<div data-mb-exercise="ch23-ex05">

比较 $\rho=I_2/2$ 与纯态 $\omega=|0\rangle\langle0|$。求 $D,f$，计算第三式 (23.5) 的非负平方差，并解释为何该例不满足右界等号。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
