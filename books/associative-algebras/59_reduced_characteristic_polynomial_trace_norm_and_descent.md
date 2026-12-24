# 第五十九章　约化特征多项式、迹与范数：矩阵不在底域上仍能取行列式

中心单代数 $A$ 在分裂域上成为矩阵代数，但对 $a\in A$ 取矩阵迹、行列式以及特征多项式，看起来依赖于选择分裂域和分裂同构。本章证明这些量实际上属于底域，且不依赖任何这样的选择。它们成为非交换代数上最基本的标量不变量：约化范数给出元素可逆性的精确判据，约化特征多项式满足 Cayley–Hamilton 恒等式，而和通常左乘线性算子的特征多项式相比，其次数只有代数次数而非代数的向量空间维数。

## 59.1 分裂假设与 Galois 下降

设 $F$ 为域，$A$ 为次数 $n$ 的中心单 $F$ 代数，$\dim_F A=n^2$。本章显式假设 $A$ 具有一个有限 Galois 分裂域 $L/F$；对于无限 $F$，第五十八章已证明其除代表含有次数为指数的满次数分离子域，它分裂该除代表及 $A$，再取这个有限分离扩张的 Galois 闭包即可得到所需的 $L$。以下所有证明在这一假设下适用于任何特征，不需要 $n$ 在 $F$ 中可逆。我们不以分裂域存在性代替所要证明的不变量下降性。

固定一个 $L$ 代数同构
$$
 \phi:A_L=A\otimes_F L\longrightarrow M_n(L).
$$
令 $\Gamma=\operatorname{Gal}(L/F)$。对于 $\sigma\in\Gamma$，$A_L$ 上有半线性代数自同构 $1\otimes\sigma$，经 $\phi$ 运输到矩阵代数记作 $S_\sigma$。又以 $\sigma_M$ 表示对矩阵条目逐项施加 $\sigma$ 的半线性自同构。复合 $S_\sigma\sigma_M^{-1}$ 为 $L$ 线性代数自同构：两个半线性系数作用正好抵消。由第四十八章 Skolem–Noether 定理，存在 $P_\sigma\in\operatorname{GL}_n(L)$ 使
$$
 S_\sigma(T)=P_\sigma\sigma_M(T)P_\sigma^{-1}.
 \tag{59.1}
$$
对于 $a\in A$，其标量扩张 $a\otimes1$ 被 $1\otimes\sigma$ 固定，所以 $T=\phi(a\otimes1)$ 满足
$$
 T=P_\sigma\sigma_M(T)P_\sigma^{-1}.
$$
这意味着 $T$ 与逐项应用 $\sigma$ 的矩阵共轭，即使矩阵条目本身不在 $F$，它的共轭不变量也可能在 $F$。

## 59.2 约化特征多项式的定义与独立性

对 $a\in A$，考虑
$$
 P_a(t)=\det(tI_n-\phi(a\otimes1))\in L[t].
$$
由 (59.1) 与行列式的共轭不变性，
$$
 \begin{aligned}
 \sigma(P_a(t))
 &=\det(tI_n-\sigma_M(T))\\
 &=\det(tI_n-T)=P_a(t),
 \end{aligned}
$$
其中 $\sigma$ 只作用于系数。因此各系数都在 Galois 固定域 $F$ 中。若改变分裂同构而保持同一个分裂域，两同构的复合给出全矩阵代数的 $L$ 线性自同构，按 Skolem–Noether 它是内部共轭，所以行列式多项式不变。

若另选有限 Galois 分裂域 $L'/F$ 及分裂同构，可把两个域嵌入一个代数闭包，取其合域 $M=LL'$。两同构同时标量扩张，得到 $A_M$ 到 $M_n(M)$ 的两个 $M$ 线性代数同构，其相对变换仍是内部共轭。故得到相同的 $P_a(t)$；因为原系数已在 $F$，两计算结果在 $F[t]$ 中相等。对于任意其他分裂域（包括超越扩张），可在一个同时容纳两个 $F$ 域的公共扩域上作同样比较；这样的公共扩域可取含该新分裂域的一个代数闭包并嵌入原有限扩张 $L$。同构及行列式对标量扩张保持，故结论仍成立。

**定义。** 上述首一次数 $n$ 多项式称为 $a$ 的约化特征多项式，记 $\chi_a^\mathrm{red}(t)$。定义约化迹与约化范数
$$
 \operatorname{Trd}_A(a)=\operatorname{tr}(\phi(a\otimes1)),\qquad
 \operatorname{Nrd}_A(a)=\det(\phi(a\otimes1)).
$$
这两个量分别由约化特征多项式的 $t^{n-1}$ 系数的负数与常数项乘 $(-1)^n$ 给出，所以属于 $F$ 且与选择无关：
$$
 \chi_a^\mathrm{red}(t)=t^n-\operatorname{Trd}(a)t^{n-1}
       +\cdots+(-1)^n\operatorname{Nrd}(a).
 \tag{59.2}
$$
在次数一的情形 $A=F$，定义恰是 $\chi_a^\mathrm{red}(t)=t-a$、迹和范数均为 $a$，没有例外。

约化不变量也与改换底域相容。若 $E/F$ 任意扩张，原分裂域 $L$ 可嵌入 $E$ 的一个代数闭包所含的有限分离扩张，取其在 $E$ 上的 Galois 闭包得到 $A_E$ 的有限 Galois 分裂域。对于来自 $A$ 的元素，其约化不变量在 $E$ 上的计算等同于原 $F$ 上的结果嵌入 $E$。这说明不变量不只是描述某个给定的分裂表示。

## 59.3 基本性质与可逆性判据

矩阵迹是线性的且满足 $\operatorname{tr}(TU)=\operatorname{tr}(UT)$；矩阵行列式满足乘法性。将这些等式在一个分裂域上应用并利用 $F$ 嵌入到该域，直接得到
$$
 \begin{aligned}
 \operatorname{Trd}(\lambda a+\mu b)
 &=\lambda\operatorname{Trd}(a)+\mu\operatorname{Trd}(b),\\
 \operatorname{Trd}(ab)&=\operatorname{Trd}(ba),\\
 \operatorname{Nrd}(ab)&=\operatorname{Nrd}(a)\operatorname{Nrd}(b),\\
 \operatorname{Trd}(\lambda1)&=n\lambda,\qquad
 \operatorname{Nrd}(\lambda1)=\lambda^n
 \end{aligned}
 \tag{59.3}
$$
其中 $a,b\in A$，$\lambda,\mu\in F$，最后一行从标量矩阵直接得到。注意在特征整除 $n$ 时，$\operatorname{Trd}(1)=0$，这并不意味着整个约化迹映射为零。

**定理（约化 Cayley–Hamilton）。** 任意 $a\in A$ 满足 $\chi_a^\mathrm{red}(a)=0$。特别地
$$
 a\in A^\times\quad\Longleftrightarrow\quad\operatorname{Nrd}(a)\ne0.
 \tag{59.4}
$$

**证明。** 在一个分裂域上，矩阵 $T=\phi(a\otimes1)$ 满足其普通 Cayley–Hamilton 恒等式。因此 $\phi(\chi_a^\mathrm{red}(a)\otimes1)=0$。因为 $\phi$ 是同构而 $A\to A_L$ 单射（选一组底域基即可看出），所以 $\chi_a^\mathrm{red}(a)=0$ 在 $A$ 中成立。

若 $a$ 可逆，则矩阵像可逆，行列式非零。如果 $\operatorname{Nrd}(a)\ne0$，写
$$
 \chi_a^\mathrm{red}(t)=t^n+c_{n-1}t^{n-1}+\cdots+c_1 t+c_0
$$
其中 $c_0=(-1)^n\operatorname{Nrd}(a)\ne0$。Cayley–Hamilton 恒等式给出
$$
 a\left(-c_0^{-1}(a^{n-1}+c_{n-1}a^{n-2}+\cdots+c_1)\right)=1.
$$
括号内表达式是 $a$ 的中心系数多项式，同 $a$ 交换，故也是左逆，说明 $a$ 可逆。$n=1$ 时直接由 $A=F$ 知道这一结论。证毕。

约化范数因此是定义在 $A^\times$ 上到 $F^\times$ 的群同态，但它不必满射：例如在实四元数中，非零元素的约化范数总是正数。定义范数与确定它的像是两个不同层次的问题。

## 59.4 与普通左乘特征多项式的关系

对 $a\in A$，令 $L_a:A\to A$ 为底域线性左乘 $x\mapsto ax$。这是作用在 $n^2$ 维 $F$ 向量空间上的通常线性算子，其普通特征多项式记 $\chi_{L_a}(t)$。在分裂域上识别 $A_L$ 为 $M_n(L)$，$L_a$ 成为左乘矩阵 $T$。将整个矩阵空间按列分成 $n$ 份 $L^n$ 的直和，每一列左乘都由 $T$ 独立作用，所以
$$
 \boxed{\chi_{L_a}(t)=(\chi_a^\mathrm{red}(t))^n,\quad
 \operatorname{tr}(L_a)=n\operatorname{Trd}(a),\quad
 \det(L_a)=\operatorname{Nrd}(a)^n.}
 \tag{59.5}
$$
第一式从块对角矩阵的特征多项式相乘得到，后两式由迹与行列式计算同样得到。底域上的相应多项式扩张标量时保持，因此等式在 $F$ 中成立。右乘算子 $R_a(x)=xa$ 则按行看出每行作用由 $T^{\mathsf T}$ 给出相同特征多项式，因此三式对右乘也同样成立。

重要的是即使特征导致 $n=0$ 在域中成立，约化迹仍通过 (59.2) 良定义；此时不能用通常迹除以 $n$ 来恢复。约化特征多项式也没有要求通过取普通特征多项式的 $n$ 次根计算，正是先用分裂矩阵定义才避免了特征带来的额外困难。

## 59.5 四元数的约化不变量

设 $A=\mathbb H$，底域为实数，取元素
$$
 a=t+xi+yj+zk\qquad(t,x,y,z\in\mathbb R).
$$
采用第五十七章中复分裂表示，记复数虚单位为 $\iota$，有
$$
 i\mapsto\begin{pmatrix}\iota&0\\0&-\iota\end{pmatrix},
 \quad j\mapsto\begin{pmatrix}0&1\\-1&0\end{pmatrix},
 \quad k\mapsto\begin{pmatrix}0&\iota\\\iota&0\end{pmatrix}.
$$
因此
$$
 T=\begin{pmatrix}
 t+x\iota&y+z\iota\\
 -y+z\iota&t-x\iota
 \end{pmatrix},
$$
直接取迹及行列式得到
$$
 \operatorname{Trd}(a)=2t,\qquad
 \operatorname{Nrd}(a)=t^2+x^2+y^2+z^2,\qquad
 \chi_a^\mathrm{red}(s)=s^2-2ts+(t^2+x^2+y^2+z^2).
$$
所以四元数通常的共轭范数就是作为实中心单代数的约化范数。也可直接看到 $a\overline a$ 等于这个实数，$a+\overline a=2t$，与约化 Cayley–Hamilton 完全一致。作为四维实空间上的左乘，普通特征多项式则为上述二次多项式的平方。它的迹为 $4t$，行列式为约化范数的平方，明确展示了两种维数对应的不变量差别。

## 习题

<div data-mb-exercise="ch59-ex01">

对 $A=M_3(F)$、$a=\left(\begin{smallmatrix}1&2&0\\0&3&4\\0&0&-1\end{smallmatrix}\right)$，求约化特征多项式、约化迹、约化范数，并写出左乘算子的特征多项式。

</div>

<div data-mb-exercise="ch59-ex02">

在 $A=M_2(\mathbb F_2)$ 中取 $a=E_{11}$。计算 $\operatorname{Trd}(a)$、$\operatorname{Nrd}(a)$ 与普通左乘算子的迹，说明为什么不能用普通迹除以代数次数恢复约化迹。

</div>

<div data-mb-exercise="ch59-ex03">

在实四元数代数上取 $a=1+2i-j+3k$。求约化特征多项式、约化范数、普通左乘行列式及 $a^{-1}$。

</div>

<div data-mb-exercise="ch59-ex04">

设 $A$ 次数 $n$，$a\in A$、$\lambda\in F$。证明 $\chi_{a+\lambda1}^\mathrm{red}(t)=\chi_a^\mathrm{red}(t-\lambda)$，并求 $\operatorname{Trd}(a+\lambda1)$。

</div>

<div data-mb-exercise="ch59-ex05">

用约化 Cayley–Hamilton 的多项式公式，证明任何次数二的中心单代数中若 $\operatorname{Nrd}(a)\ne0$，则
$a^{-1}=\operatorname{Nrd}(a)^{-1}(\operatorname{Trd}(a)1-a)$。再解释该式在特征二下仍成立。

</div>
