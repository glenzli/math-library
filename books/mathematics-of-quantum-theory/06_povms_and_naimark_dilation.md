# 第六章　不互相正交的测量结果，怎样分到总概率一

前几章的测量由一组正交投影给出。若直接在二维系统上取三张指向不同状态的秩一投影，就不能把它们原样当作三个测量结果：三张投影的概率之和可能超过一。不过，把它们按适当的比例缩小，有时三个概率就能对每个状态都恰好加到一。本章从混合制备时概率应怎样变化出发，说明允许哪些矩阵；再把这类测量放到带辅助系统的大空间中，看看它为何仍可以由正交测量实现。

## 6.1 仿射概率给出正算符

设 $\mathcal H$ 是有限维复内积空间，状态为密度矩阵 $\rho\succeq0$、$\operatorname{tr}\rho=1$。用 $A^\dagger$ 表示共轭转置。对一个固定的结果集合 $\{1,\ldots,r\}$，若读数只取决于所制备的 $\rho$，而混合两种制备时按混合比例得到相应的统计，则结果概率 $p_j$ 关于状态是实仿射函数：对 $0\le t\le1$，
$$
p_j(t\rho+(1-t)\sigma)=t p_j(\rho)+(1-t)p_j(\sigma).
$$

**定义 6.1（效应与有限正算符值测度）。** 一个满足 $0\preceq E\preceq I$ 的算符称为**效应**。一列正算符 $(E_j)_{j=1}^r$ 若满足 $\sum_j E_j=I$，称为有限 **POVM**（正算符值测度），以 $\operatorname{tr}(\rho E_j)$ 给出第 $j$ 个结果的概率。任取其中一个算符，因为其余者之和仍为正，它自然是效应。正交投影族只是其中每项满足 $E_j^2=E_j$ 且不同项正交的情形。

**定理 6.2（有限结果概率的表示）。** 若每个 $p_j$ 都是状态空间上的仿射函数，且对任意状态非负、各 $j$ 之和为 $1$，则存在唯一的 POVM 使 $p_j(\rho)=\operatorname{tr}(\rho E_j)$。反过来，POVM 给出的概率满足这些条件。

**证明。** 固定一个 $j$，对任意非零正半定矩阵 $A$ 用其迹归一化后定义
$$
\ell(A)=\operatorname{tr}A\,p_j(A/\operatorname{tr}A),\qquad \ell(0)=0.
$$
非零正半定矩阵迹正，故定义有意义。对 $A,B\succeq0$，$(A+B)/\operatorname{tr}(A+B)$ 是由两迹给出权重的归一化状态混合，从而 $\ell(A+B)=\ell(A)+\ell(B)$；零项的情形也成立。$\ell$ 对非负实数齐次。任一自伴矩阵都可写成两个正半定矩阵之差（把正、负特征值分开），于是规定 $\ell(A-B)=\ell(A)-\ell(B)$。若 $A-B=A'-B'$，则 $A+B'=A'+B$，用正锥的可加性可知这个规定与分解无关，所以得到整个自伴矩阵实向量空间上的线性泛函。

这个实向量空间的内积是 $\langle H,K\rangle_{\mathrm{HS}}=\operatorname{tr}(HK)$，因此按有限维内积表示，有唯一自伴矩阵 $E_j$ 使 $\ell(H)=\operatorname{tr}(HE_j)$。对单位向量 $\psi$ 的纯态，$\langle\psi,E_j\psi\rangle=p_j(|\psi\rangle\langle\psi|)\ge0$，故 $E_j\succeq0$。又对所有单位向量，$\langle\psi,(\sum_jE_j-I)\psi\rangle=0$，由自伴矩阵的谱分解知 $\sum_jE_j=I$。反过来，若给定 POVM，则 $\operatorname{tr}(\rho E_j)=\operatorname{tr}(E_j^{1/2}\rho E_j^{1/2})\ge0$，迹的线性给仿射性、单位分解给总概率一。

这个证明只确定了每个结果的概率，完全没有指定结果发生后系统该处于什么状态。若对若干结果不作区分，合并事件的效应就是那些 $E_j$ 之和，概率仍直接相加。

## 6.2 在大一点的空间里做正交测量

**命题 6.3（有限维 Naimark 扩张）。** 给定 $\mathcal H$ 上的 POVM $(E_j)_{j=1}^r$，设 $\mathcal K=\mathbb C^r$ 的标准正交基为 $e_1,\ldots,e_r$。定义
$$
V\psi=\sum_{j=1}^r E_j^{1/2}\psi\otimes e_j,\qquad
P_j=I_{\mathcal H}\otimes |e_j\rangle\langle e_j|.
$$
则 $V:\mathcal H\to\mathcal H\otimes\mathcal K$ 是等距嵌入，$P_j$ 是联合空间上的一组正交投影，并且 $V^\dagger P_jV=E_j$。所以先把 $\rho$ 嵌入为 $V\rho V^\dagger$、再正交测量辅助系统，恰好给出原 POVM 的概率。

**证明。** 由辅助基正交，$V^\dagger V=\sum_j (E_j^{1/2})^\dagger E_j^{1/2}=\sum_j E_j=I$。投影 $P_j$ 只留下 $V$ 中带有 $e_j$ 的一项，故 $V^\dagger P_j V=E_j$。于是
$$
\operatorname{tr}(P_jV\rho V^\dagger)=\operatorname{tr}(V^\dagger P_jV\rho)
=\operatorname{tr}(E_j\rho).
$$
此处矩形乘积的两种迹也相等，可用矩阵元求和验证。若从 $\mathcal H\otimes\mathbb C e_1$ 出发，映射 $\psi\otimes e_1\mapsto V\psi$ 是两个等维子空间间的等距同构。在有限维中将两边的正交基都补成全空间的正交基，就把它延拓成 $\mathcal H\otimes\mathcal K$ 上的幺正算符。这样便可以准备固定辅助初态、作幺正变换，再测辅助系统。

扩张中的 $P_j$ 是投影，但压回小空间的 $E_j$ 不必仍是投影，因为 $P_j$ 可能把嵌入的子空间的一部分送到它外面。这里得到的是一个具体可验算的等距扩张，并未声称选的辅助空间最小。关于测量与辅助系统的物理解释，可参阅 [Preskill 的课程讲义第三章](https://preskill.caltech.edu/ph219/)。

## 6.3 同一组概率不保证同一套状态更新

用一组算符 $M_j$ 满足 $M_j^\dagger M_j=E_j$ 来实现一次测量，若结果 $j$ 的概率非零，可定义这次实现的条件状态为
$$
\rho_j=\frac{M_j\rho M_j^\dagger}{\operatorname{tr}(\rho E_j)} .
\tag{6.5}
$$
这个矩阵为正、迹为一：分子正性来自合同变换，其迹正好等于分母。命题 6.3 在辅助投影后保留系统一侧所得的选择是 $M_j=E_j^{1/2}$。换成 $M'_j=U_jE_j^{1/2}$，其中 $U_j$ 是任意幺正算符，仍有相同的 $(M'_j)^\dagger M'_j=E_j$；这可以理解为读出 $j$ 后再对系统作依赖于结果的幺正操作。因此两个实现的每个 $p_j(\rho)$ 完全一样，条件状态却可能不同。

**例题 6.4（相同的读数概率，不同的后续状态）。** 在 $\mathbb C^2$ 取 $E_+=\operatorname{diag}(4/5,1/5)$、$E_-=I-E_+$。输入 $\psi=(1,1)^{\mathsf T}/\sqrt2$。结果 $+$ 的概率是 $1/2$。若取 $M_+=E_+^{1/2}$，归一化后的纯态向量是 $(2,1)^{\mathsf T}/\sqrt5$；若在该结果后交换两个坐标，成为 $(1,2)^{\mathsf T}/\sqrt5$。两种状态在标准正交基中的第一种结果概率分别是 $4/5$ 与 $1/5$。因此在只记录概率的 POVM 中，不能把后续可能观察出的差异也当作已经指定了。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　给一个效应 $E$，证明 $\operatorname{tr}(\rho E)$ 在所有密度矩阵上恰取从 $E$ 的最小特征值到最大特征值的整个闭区间。若它对任意状态都是同一个数 $c$，说明 $E$ 必须是什么。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　在 $\mathbb C^2$ 取 $\psi_j=(1,\omega^j)^{\mathsf T}/\sqrt2$（$j=0,1,2$，$\omega=e^{2\pi i/3}$）。证明 $E_j=(2/3)|\psi_j\rangle\langle\psi_j|$ 组成一个 POVM，并计算标准基第一个单位向量与 $\psi_0$ 两种输入的结果概率。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　取 $E_0=E_1=I/2$。比较 $(M_0,M_1)=(I/\sqrt2,I/\sqrt2)$ 与 $(M_0',M_1')=(I/\sqrt2,U/\sqrt2)$ 两个实现，其中 $U$ 交换二维标准基向量。当输入为第一个标准基向量时，分别求结果概率、结果 $1$ 的条件态和忽略结果后的平均态。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　设 $V$ 是任意等距嵌入、$P$ 为大空间上的正交投影，令 $E=V^\dagger PV$。证明 $E$ 是正交投影当且仅当 $P$ 保持 $\operatorname{ran}V$，即 $P(\operatorname{ran}V)\subseteq\operatorname{ran}V$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　在 $\mathbb C^3$ 先用三个标准基投影 $P_1,P_2,P_3$ 作平方根状态更新的测量，然后只保留「$1$ 或 $2$」还是「$3$」这一粗标签。另一做法是直接对 $P_1+P_2$ 与 $P_3$ 作平方根状态更新。两者的粗标签概率是否相同？取 $\psi=(e_1+e_2)/\sqrt2$ 比较「$1$ 或 $2$」出现后的条件态。

</div>
