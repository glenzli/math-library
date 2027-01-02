# 第四十九章　交换群的扭曲群代数：交换子配对怎样定出矩阵块

有限阿贝尔群的不可约复表示均为一维，但其不可约射影表示可以具有更高维数。矩阵代表元乘积的交换关系定义一个交替双特征，称为交换子配对。本章证明配对刻画乘子的上同调类，其退化核确定扭曲群代数的中心及全矩阵代数分块，从而给出不可约模的数目与维数。

## 49.1 换序数据与交替双特征

设 $A$ 是有限阿贝尔群，以下采用加法记号。给定归一化复二余循环 $\alpha$，记

$$
 \beta(a,b)=\frac{\alpha(a,b)}{\alpha(b,a)}.
$$

称函数 $\beta:A\times A\to\mathbb C^\times$ 为**交替双特征**，若它在各变量上分别为群同态，即 $\beta(a+a',b)=\beta(a,b)\beta(a',b)$、$\beta(a,b+b')=\beta(a,b)\beta(a,b')$，且对任意 $a$ 有 $\beta(a,a)=1$。由 $1=\beta(a+b,a+b)=\beta(a,a)\beta(a,b)\beta(b,a)\beta(b,b)$ 得 $\beta(a,b)=\beta(b,a)^{-1}$。

**命题。** 式中 $\beta$ 为交替双特征，仅依赖于 $\alpha$ 的上同调类。

**证明。** 在[扭曲群代数](48_projective_representations_and_multiplier_cocycles.md)中，$u_au_b=\beta(a,b)u_bu_a$，故 $\operatorname{Ad}u_a(u_b)=\beta(a,b)u_b$。由于 $u_au_{a'}=\alpha(a,a')u_{a+a'}$，非零标量不改变共轭作用，因此 $\operatorname{Ad}u_a\operatorname{Ad}u_{a'}=\operatorname{Ad}u_{a+a'}$。将两端作用于 $u_b$，比较系数得 $\beta(a+a',b)=\beta(a,b)\beta(a',b)$。对于第二变量，将共轭作用施加于 $u_bu_{b'}=\alpha(b,b')u_{b+b'}$，由乘法相容性及 $\alpha(b,b')\ne0$ 得 $\beta(a,b+b')=\beta(a,b)\beta(a,b')$。对角值由定义为1。最后，$\delta c(a,b)=c(a)c(b)/c(a+b)$ 在阿贝尔群上对称，故更换二余循环为 $\alpha\delta c$ 不改变定义配对的商。

## 49.2 双特征恰刻画乘子的余循环类

**定理。** 从 $H^2(A,\mathbb C^\times)$ 到交替双特征群的映射 $[\alpha]\mapsto\beta$ 是同构。

**证明。** 这个映射保持逐点乘法。先证明满射。选取循环分解 $A=\bigoplus_{i=1}^r C_{n_i}$ 与对应生成元 $e_i$。以坐标 $a_i,b_i$ 表示元素，给定交替双特征 $\beta$ 后定义

$$
 \alpha(a,b)=\prod_{i<j}\beta(e_i,e_j)^{a_i b_j}.
$$

由双乘法性，$\beta(e_i,e_j)^{n_i}=\beta(n_ie_i,e_j)=1$、$\beta(e_i,e_j)^{n_j}=1$，因此定义不依赖各坐标的整数代表。所得函数在各变量上分别乘法，且在任一变量为零时取1；于是 $\alpha(a,b)\alpha(a+b,c)=\alpha(a,b)\alpha(a,c)\alpha(b,c)=\alpha(b,c)\alpha(a,b+c)$，满足归一化二余循环条件。由交替性及双乘法性，配对值按循环坐标展开为
$\prod_{i<j}\beta(e_i,e_j)^{a_i b_j-b_i a_j}=\beta(a,b)$。

再证明单射。若 $\beta\equiv1$，各基元素两两交换，扭曲群代数为交换代数。每个 $u_{e_i}$ 的 $n_i$ 次幂为单位元的非零标量倍 $c_i u_0$（可逆性保证 $c_i\ne0$），取复数 $t_i$ 使 $t_i^{n_i}=c_i^{-1}$，令 $v_i=t_i u_{e_i}$，则 $v_i^{n_i}=u_0$。各 $v_i$ 交换，因而 $v_a=\prod_i v_i^{a_i}$ 与坐标代表选择无关，满足 $v_0=u_0$ 及 $v_av_b=v_{a+b}$。每个 $v_a$ 是 $u_a$ 的非零倍 $c(a)u_a$，于是 $c(a)c(b)\alpha(a,b)/c(a+b)=1$，即 $\alpha=(\delta c)^{-1}$，故上同调类为单位类。核为平凡子群，结合满射性得同构。

特别地，每个 $\beta(e_i,e_j)$（$i<j$）可独立取为任一个 $\gcd(n_i,n_j)$ 次单位根：对角值取1，反序值取其逆，将所有值按双乘法性延拓至循环坐标。因为所选值的阶整除两个相应阶数，此延拓良定义且交替（对角乘积的成对逆因子抵消），故无其他约束。由同构定理，这也给出有限阿贝尔群的乘子上同调类数为 $\prod_{i<j}\gcd(n_i,n_j)$，空积取1。

## 49.3 退化核给出中心和每个矩阵块的尺寸

令

$$
R=\{a\in A:\beta(a,b)=1\text{ 对所有 }b\in A\}.
$$

称 $R$ 为交替配对的**退化核**（radical）。由双乘法性，$R=\bigcap_{b\in A}\ker(\beta(\cdot,b))$ 是子群；由交替性，$\beta(a,b)=1$ 对所有 $a\in A$ 成立的那些 $b$ 也构成同一个 $R$。这里的退化核是群的子群，而非扭曲群代数的 Jacobson 根；后者在复数域上因半单性为零。

**定理。** 复扭曲群代数 $\mathbb C^\alpha[A]$ 同构于 $|R|$ 个矩阵代数 $M_d(\mathbb C)$ 的直积，其中共同阶数 $d=\sqrt{|A|/|R|}$ 为正整数。因此在固定乘子 $\alpha$ 并以实际矩阵代表族的线性交织同构为等价关系时，不可约模恰有 $|R|$ 个同构类型，每个维数为 $d$。若仅保留射影类，则不同上述模同构类型可能给出同一个射影作用。

**证明。** 代数元素位于中心，当且仅当与每个基元素 $u_b$ 交换，亦即被各 $\operatorname{Ad}u_b$ 固定。对 $z=\sum_{a\in A}z_a u_a$，共轭给 $\operatorname{Ad}u_b(z)=\sum_{a\in A}z_a\beta(b,a)u_a$。由基线性无关，非零系数 $z_a$ 只能对应所有 $\beta(b,a)=1$ 的元素 $a$，即 $a\in R$；反之任一 $u_r$（$r\in R$）均为中心元素。因此中心 $Z=\operatorname{span}_{\mathbb C}\{u_r:r\in R\}$。限制到 $R$ 的二余循环具有平凡配对，按照上一节的单射性证明重新缩放各 $u_r$ 为 $v_r$，使 $v_rv_s=v_{r+s}$。各 $v_r$ 仍为中心的一组基，所以中心同构于普通群代数 $\mathbb C[R]$。其原始中央幂等元为

$$
e_\chi=\frac1{|R|}\sum_{r\in R}\chi(r)^{-1}v_r
$$

其中 $\chi$ 遍历 $R$ 的全部线性复特征标。由有限阿贝尔群的特征标正交性，这些非零幂等元两两正交、和为单位元，且 $Ze_\chi=\mathbb C e_\chi$，故均为原始中央幂等元。选 $A/R$ 的代表元集合 $S$。每个 $u_s$ 左乘各中心基元素 $v_r$ 后得到 $u_{s+r}$ 的非零标量倍，因此整个代数分解为 $\bigoplus_{s\in S}u_sZ$；因为不同陪集不相交，各项确为直和。乘以 $e_\chi$ 后，每个 $u_sZe_\chi=u_s\mathbb C e_\chi$ 为一维（$u_s$ 可逆），且不同陪集的项仍为直和，故中央块维数为 $|A/R|$。由复半单代数的矩阵代数分解，每个原始中央幂等元对应恰一个全矩阵代数 $M_{d_\chi}(\mathbb C)$，所以 $d_\chi^2=|A/R|$，全部矩阵块的阶数相同。每块有唯一的不可约模同构类型，维数为 $d_\chi$，而 $|\widehat R|=|R|$，故得到结论。重新选取中心基可能改变特征标编号，不改变数量和维数。

例如在 $C_n\times C_n$ 上取 $\alpha((a,b),(c,d))=\zeta^{ad}$，其中 $\zeta$ 的阶为 $h\mid n$。所得配对为 $\zeta^{ad-bc}$，所以 $R$ 由两个坐标均被 $h$ 整除的元素构成，代数有 $(n/h)^2$ 个 $h$ 阶矩阵块。$\zeta$ 本原时，虽然原群为阿贝尔群，扭曲群代数为一个 $n$ 阶全矩阵块。

## 习题

<div data-mb-exercise="ch49-ex01">

求 $A=C_3\times C_6\times C_{10}$ 的复乘子上同调类的数目。说明每对不同循环生成元的配对值的可能取值数。

</div>

<div data-mb-exercise="ch49-ex02">

取 $A=C_6\times C_6$、$\zeta$ 为本原六次单位根，令 $\alpha((a,b),(c,d))=\zeta^{2ad}$。求配对、退化核和扭曲群代数的矩阵块分解。

</div>

<div data-mb-exercise="ch49-ex03">

令 $A=C_2\times C_2\times C_3$，乘子 $\alpha$ 只在前两个坐标上取 $(-1)^{ad}$（参照习题 48.3）。求中心与各矩阵块，说明如何利用最后一个 $C_3$ 的生成元的作用区分三个不可约模。

</div>

<div data-mb-exercise="ch49-ex04">

在 $C_n\times C_n$ 上令 $\zeta$ 为本原 $n$ 次单位根。在以 $v_0,\ldots,v_{n-1}$ 为基的空间上定义算子 $Xv_j=\zeta^jv_j,\ Yv_j=v_{j+1}$（下标模 $n$）。验证矩阵代表 $U_{(a,b)}=Y^bX^a$ 的乘子，并独立于矩阵块分解定理证明此表示不可约。

</div>

<div data-mb-exercise="ch49-ex05">

若 $A$ 是有限阿贝尔群，证明 $\mathbb C^\alpha[A]$ 交换、乘子类平凡、所有不可约模一维，三者等价。证明整数 $|A|/|R|$ 为完全平方数，无需假定交替配对的标准形。

</div>
