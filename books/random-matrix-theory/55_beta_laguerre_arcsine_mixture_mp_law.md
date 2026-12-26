# 第五十五章　双对角 Gram 的整体谱：由局部反正弦分布拼成 MP 律

上一章从一条慢变的连接曲线得到了半圆律。换成 Laguerre 的双对角 Gram 阵后，三对角的对角元不再为零，因此闭路可以前进、后退，也可以停在原位。把每个位置的两种系数临时固定，它对应一个很简单的反正弦谱；真正的 Marchenko–Pastur 律来自把这一族位置依赖的局部谱平均。

## 55.1　先冻结双对角变量，再读慢变系数

取整数 $m\ge p=p_m\ge1$，$m\to\infty$，且 $p_m/m=\gamma_m\to\gamma\in(0,1]$。令 $B$ 为第五十三章参数 $\beta_m>0$ 的双对角模型，$J=B^\mathsf TB$。固定系数的上双对角阵 $B^0$ 取
$$
x_j^0=\sqrt{1-(j-1)/m},\qquad y_j^0=\sqrt{\gamma_m-j/m}\qquad(1\le j<p)
$$
（$x_j^0$ 的式子也用于 $j=p$），令 $J^0=(B^0)^\mathsf T B^0$。对 $u\in[0,\gamma_m]$，设
$$
a_m(u)=1+\gamma_m-2u,\qquad b_m(u)=\sqrt{(1-u)(\gamma_m-u)}.
$$
若 $u_j=(j-1)/m$，则 $J^0$ 自第二行起的对角为 $a_m(u_j)$，第一行例外，值为一。连接第 $j$ 与 $j+1$ 行的元素为 $\sqrt{(1-u_j)(\gamma_m-u_j-1/m)}$，同 $b_m(u_j)$ 的差不超过 $m^{-1/2}$。这是因为非负根号内的两个值相差 $(1-u_j)/m$。

**命题 55.1（局部闭路的矩）。** 定义 $a(u)=1+\gamma-2u$、$b(u)=\sqrt{(1-u)(\gamma-u)}$（$0\le u\le\gamma$）。对每个固定整数 $k\ge0$，
$$
\lim_{m\to\infty}\frac1p\operatorname{Tr}[(J^0)^k]
=\frac1\gamma\int_0^\gamma\frac1{2\pi}\int_0^{2\pi}\bigl(a(u)+2b(u)\cos\theta\bigr)^k\,d\theta\,du.
\tag{55.1}
$$

**证明。** 迹展开按从 $j$ 回到 $j$ 的长为 $k$ 的三对角路径求和，每一步大小是 $-1,0,1$。若 $j$ 距边界超过 $k+1$，所有总位移为零的序列都存在，且不会访问例外的第一行。在这些路径上，原地步所用的对角元与 $a_m(u_j)$ 相差 $O_k(m^{-1})$。上下步与 $b_m(u_j)$ 相差 $O_k(m^{-1/2})$，因为相邻 $O(k)$ 个位置的根号内的乘积相差 $O_k(m^{-1})$。各系数统一有界，将一个产品中的 $k$ 个因子逐个替换，故每条路径的误差趋零，且对起点一致。例外起点数至多 $2(k+2)$，每个起点至多 $3^k$ 条路径，所以它们在归一化迹中的贡献趋零。

冻结在一个起点后，回到原点的路径权之和就是 Laurent 多项式 $(a_m(u_j)+b_m(u_j)z+b_m(u_j)z^{-1})^k$ 的常数项；在 $z=e^{i\theta}$ 上做角平均提取该项。最后按 $j$ 做 Riemann 和：可写作先选 $t=(j-1)/p\in[0,1]$，再代入 $u_j=\gamma_m t$。此时角积分的被积函数关于 $(\gamma_m,t,\theta)$ 连续且统一有界，$\gamma_m\to\gamma$ 时一致趋于相应函数。取网格极限再换回 $u=\gamma t$ 得 (55.1)。$k=0$ 时两侧均为一。证毕。

## 55.2　混合后的柯西变换只剩一个根号

**命题 55.2（反正弦混合等于 Marchenko–Pastur 分布）。** 设 $U$ 均匀分布于 $[0,\gamma]$，$\Theta$ 独立且均匀分布于 $[0,2\pi]$。则 $a(U)+2b(U)\cos\Theta$ 的分布就是第五章定义的 $\mu_\gamma$。

**证明。** 给定 $u$ 时，变量取值在
$$
[a(u)-2b(u),a(u)+2b(u)]
=\left[\bigl(\sqrt{1-u}-\sqrt{\gamma-u}\bigr)^2,\bigl(\sqrt{1-u}+\sqrt{\gamma-u}\bigr)^2\right].
$$
右端不超过 $b_\gamma=(1+\sqrt\gamma)^2$。左端不低于 $a_\gamma=(1-\sqrt\gamma)^2$：若 $\gamma<1$，根号差为 $(1-\gamma)/(\sqrt{1-u}+\sqrt{\gamma-u})$，分母随 $u$ 不增；若 $\gamma=1$，根号差恒为零。对任意实数 $z>b_\gamma$，先对 $\Theta$ 积分。使用
$$
\frac1{2\pi}\int_0^{2\pi}\frac{d\theta}{A-D\cos\theta}
=\frac1{\sqrt{A^2-D^2}}\qquad(A>D\ge0),
$$
其中取正根。其证明是将区间改写为 $(-\pi,\pi)$，令 $t=\tan(\theta/2)$，右式由 $\pi^{-1}\int_{\mathbb R}dt/[(A-D)+(A+D)t^2]$ 直接算出。对 $A=z-a(u),D=2b(u)$，根号下的值是
$$
(z-1-\gamma)^2-4\gamma+4zu=(z-a_\gamma)(z-b_\gamma)+4zu.
$$
于是混合分布的柯西变换为
$$
\frac1\gamma\int_0^\gamma\frac{du}{\sqrt{(z-a_\gamma)(z-b_\gamma)+4zu}}
=\frac{z+\gamma-1-\sqrt{(z-a_\gamma)(z-b_\gamma)}}{2\gamma z}.
\tag{55.2}
$$
积分上端的根号等于 $z-1+\gamma$，因为根号内是 $(z-1+\gamma)^2$ 且此数为正。式 (55.2) 正是第五章 (5.5)。在共同的紧支撑上对足够大的 $z$ 展开柯西变换，得到全矩相同；多项式逼近连续函数即证明两个分布相同。证毕。

## 55.3　足够强的条目集中保住两个谱边

**定理 55.3（一般参数的 MP 律与两端）。** 若 $\beta_m m/\log m\to\infty$，则在同一个概率空间上，$J$ 的经验谱几乎必然弱收敛到 $\mu_\gamma$，最大与最小特征值分别趋于 $b_\gamma,a_\gamma$。不同 $m$ 下的双对角阵不必独立。

**证明。** 对角与上连接元分别用引理 54.1，取 $t_m=4\sqrt{\log m/(\beta_m m)}$，对全部 $2p-1\le2m$ 个位置加总，最大条目误差超过 $t_m$ 的概率至多 $4m e^{-\beta_m m t_m^2/2}$，可对 $m$ 求和。由第一 Borel–Cantelli，引理给出的逐条误差最终同时成立。对角算子范数取最大条目，上双对角的非对角部分只是一个加权位移，算子范数也是其最大权重。所以 $\|B-B^0\|\le2t_m\to0$ 几乎必然成立。$\|B^0\|\le1+\sqrt{\gamma_m}$，因此
$$
\|J-J^0\|\le(\|B\|+\|B^0\|)\|B-B^0\|\longrightarrow0.
$$
命题 55.1–55.2 与确定阵共同紧谱界给 $J^0$ 的整体谱律，极小极大原理把结果转移到 $J$。

对上端，$\lambda_{\max}(J^0)\le\|B^0\|^2\le(1+\sqrt{\gamma_m})^2$。对下端，记 $d_j=(J^0)_{jj}$、$e_j=(J^0)_{j,j+1}$，边界取 $e_0=e_p=0$。用 $2|v_jv_{j+1}|\le v_j^2+v_{j+1}^2$ 得 $\lambda_{\min}(J^0)\ge\min_j(d_j-e_{j-1}-e_j)$。对 $j\ge2$，除边界外的两项 $e$ 均与 $b_m(u_j)$ 相差 $O(m^{-1/2})$，最后一行缺掉的 $e_p$ 仅以零替换一个非负上界。所以这些行给
$$
d_j-e_{j-1}-e_j\ge a_m(u_j)-2b_m(u_j)-O(m^{-1/2})
\ge(1-\sqrt{\gamma_m})^2-O(m^{-1/2}),
$$
末不等式是命题 55.2 中关于根号差的估计。首行则有 $d_1-e_1\ge1-\sqrt{\gamma_m}\ge(1-\sqrt{\gamma_m})^2$，最后一步使用 $\sqrt{\gamma_m}\in[0,1]$。这给出确定阵谱的两侧外界。最后 $\mu_\gamma$ 的密度在 $(a_\gamma,b_\gamma)$ 内严格为正，经验谱弱极限保证在任意靠近两端的内侧开区间最终都有谱点；所以两端确实达到上述首阶常数。算子范数差趋零再将其传给 $J$。证毕。

这条证明包含固定正 $\beta$，与第四十三章针对高斯样本的结果形成不同的路径。它只提供谱边首阶极限，并不解决一般 $\beta$ 的微观间距或边缘涨落。

## 习题

[查看本章题解](SOLUTIONS.md#第五十五章)

<div data-mb-exercise="ch55-ex01">

**练习 55.1（混合的一二阶矩）。** 从 (55.1) 直接算出一阶、二阶极限矩，核对它们分别为 $1$ 和 $1+\gamma$。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2（局部谱区间不会越界）。** 对 $0<\gamma<1$，验证条件谱区间的左端关于 $u$ 不减、右端不增，并求在 $u=0$ 和 $u=\gamma$ 时的端点。

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3（数值变换的精确核对）。** 取 $\gamma=1/4,z=5$。分别用 (55.2) 积分式的根号计算与第五章的 MP 变换式算 $G_\gamma(5)$，将结果写成一个含根号的实数。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4（方阵极限的近零谱）。** 取 $p=m$ 与固定 $\beta>0$。说明 $J$ 为何各维几乎必然正定，却有 $\lambda_{\min}(J)\to0$。在冻结阵的局部符号中，最小可能值由哪个角度给出？

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5（越过一之后出现真正的零谱）。** 对一个真实的实或复标准高斯宽矩阵 $G$，设 $p/m\to\gamma>1$。把已证的窄阵结果用于 $G^*$，说明 $G^*G/m$ 的零特征值比例及其条件于正特征值的极限谱律。注意两个 Gram 矩阵的归一化分母不同。

</div>
