# 第三十七章　超过一个温度阈值的球面面积，除了平均值还能求出哪些涨落

上一章计算了给定球谐角谱时等值线的平均长度。另一种几何统计量是超过指定阈值的区域总面积：它的期望由单点正态分布给出，但不同方向的场值并非独立，面积的波动受到整条协方差核控制。本章通过 Gaussian Hermite 展开推导超阈面积方差的非负级数，并在零阈值时得到反正弦公式和奇偶角阶造成的精确约束。这些公式只需要有限球谐的理想 Gaussian 模型，不将自由度数目或角谱的最大阶误当成独立像素数。

## 37.1　标准化场与超阈面积

沿用 (36.1)，令 $Z(n)=X(n)/\sqrt v$（这里 $Z(n)$ 是场而非各个球谐系数），则每个点标准正态，相关核
$$
 \rho(t)=\frac{\sum_{\ell=0}^L(2\ell+1)C_\ell P_\ell(t)}
                  {\sum_{\ell=0}^L(2\ell+1)C_\ell},
 \qquad t\in[-1,1].
 \tag{37.1}
$$
有 $\rho(1)=1$、$|\rho(t)|\le1$。对固定标准化阈值 $a\in\mathbb R$，定义归一化超阈面积
$$
 A_a=\frac1{4\pi}\int_{S^2}{\bf1}_{\{Z(n)>a\}}\,d\sigma(n),
 \quad
 Q(a)=\int_a^\infty \varphi(z)\,dz,\quad
 \varphi(z)=\frac{e^{-z^2/2}}{\sqrt{2\pi}} .
 \tag{37.2}
$$
因为单点标准正态，Fubini 直接给 $\mathbb E A_a=Q(a)$。真实（未归一）的面积均值为 $4\pi Q(a)$；方差则须乘 $(4\pi)^2$。由上一章球面正则值结论，严格大于或大于等于阈值在面积上无差别（也可由固定点取同一阈值的概率零与 Fubini 直接推出）。

## 37.2　Hermite 展开把方差分成非负的各阶部分

使用概率论型 Hermite 多项式 $\mathrm H_k$，由生成函数
$$
 e^{tz-t^2/2}=\sum_{k=0}^\infty \frac{t^k}{k!}\mathrm H_k(z)
$$
定义。对标准正态 $G$，有 $\mathbb E[\mathrm H_k(G)\mathrm H_j(G)]=\delta_{kj}k!$；它们是 Gaussian $L^2$ 的完备正交系（常用 Hermite 展开定理）。若 $(G_1,G_2)$ 是共同标准正态的联合 Gaussian，相关系数 $r\in[-1,1]$，直接相乘两个生成函数并取期望得 $e^{rts}$，对比幂系数给
$$
 \mathbb E[\mathrm H_k(G_1)\mathrm H_j(G_2)]
 =\delta_{kj}\,k!\,r^k .
 \tag{37.3}
$$
这也允许退化的 $r=\pm1$。

对 $h_a(z)={\bf1}_{z>a}-Q(a)$，其零阶系数为零。对 $k\ge1$，由 $(\varphi\mathrm H_{k-1})'=-\varphi\mathrm H_k$，
$$
 \mathbb E[h_a(G)\mathrm H_k(G)]
 =\int_a^\infty\mathrm H_k(z)\varphi(z)dz
 =\varphi(a)\mathrm H_{k-1}(a).
$$
故在 Gaussian $L^2$ 意义下
$$
 h_a(z)=\sum_{k=1}^\infty
      \frac{\varphi(a)\mathrm H_{k-1}(a)}{k!}\mathrm H_k(z).
 \tag{37.4}
$$
Parseval 给 $\sum_{k\ge1}\varphi(a)^2\mathrm H_{k-1}(a)^2/k!=Q(a)(1-Q(a))$。所以将 (37.4) 代入 (37.3)，并用 Cauchy 不等式由截断 $L^2$ 收敛控制乘积期望，得两点超阈指示变量的协方差
$$
 c_a(r)=\varphi(a)^2\sum_{k=1}^\infty
                   \frac{\mathrm H_{k-1}(a)^2}{k!}r^k .
 \tag{37.5}
$$
由系数绝对和有限，此式在 $r\in[-1,1]$ 上一致绝对收敛。

**定理 37.1（球面超阈面积的方差级数）。** 有
$$
 \operatorname{Var}(A_a)=\varphi(a)^2\sum_{k=1}^\infty
         \frac{\mathrm H_{k-1}(a)^2}{k!}\,b_k,\qquad
 b_k=\frac12\int_{-1}^1\rho(t)^kdt .
 \tag{37.6}
$$
每个 $b_k\ge0$，故所有级数项都是非负的（即使某些点对的相关核为负）。

**证明。** 由 (37.2) 将面积方差展开为两个归一化球面积分的协方差，再使用 (37.5) 的一致绝对收敛交换求和与积分。对固定 $n$，与均匀球面积分的另一方向 $n'$ 的内积 $t=n\cdot n'$ 服从 $[-1,1]$ 上的均匀分布，这由绕 $n$ 的极坐标面积元 $2\pi\sin\theta\,d\theta$ 给出。故第 $k$ 阶积分恰为 $b_k$，得到级数。非负性可以从 Hermite 量的方差直接证明：令
$$
 B_k=\frac1{4\pi}\int_{S^2}\mathrm H_k(Z(n))\,d\sigma(n).
$$
均值零，二阶矩有限（Cauchy 与单点正态矩），由 (37.3) 得 $\operatorname{Var}(B_k)=k!b_k$，非负性随即成立。不同 $k$ 的 $B_k$ 互不相关，故 (37.6) 正是按 Hermite 阶数拆分的方差和。证毕。

## 37.3　零阶角谱与各阶角谱的作用

写归一化谱权重
$$
 p_\ell=\frac{(2\ell+1)C_\ell}{\sum_{j=0}^L(2j+1)C_j},
 \qquad \sum_\ell p_\ell=1.
$$
于是 $\rho=\sum_\ell p_\ell P_\ell$。由 Legendre 正交性，
$$
 b_1=p_0,\qquad b_2=\sum_{\ell=0}^L\frac{p_\ell^2}{2\ell+1}.
 \tag{37.7}
$$
第一式来自 $P_0\equiv1$ 且其他 Legendre 多项式积分为零；第二式由 $(1/2)\int P_\ell P_j=\delta_{\ell j}/(2\ell+1)$。因此

**推论 37.2（前两阶方差下界）。**
$$
 \operatorname{Var}(A_a)\ge
      \varphi(a)^2\left[p_0+\frac{a^2}{2}
                      \sum_{\ell=0}^L\frac{p_\ell^2}{2\ell+1}\right].
 \tag{37.8}
$$

**证明。** 在 (37.6) 仅保留 $k=1,2$ 两个非负项，取 $\mathrm H_0(a)=1,\mathrm H_1(a)=a$，再用 (37.7) 即得。证毕。

若没有零阶角谱，第一项正好消失；阈值不为零时，第二项仍为正。对单一角阶 $\ell\ge1$ 的场，有 $\operatorname{Var}(A_a)\ge\varphi(a)^2a^2/[2(2\ell+1)]$。当 $a=0$，两个低阶项都可能消失，便需要看更高 Hermite 阶次。这说明“均方角谱很大”不直接决定每个几何统计量的涨落是否大，阈值与对称性也参与其中。

## 37.4　零阈值：反正弦和反对称场的精确半面积

**命题 37.3（零水平相关的反正弦公式）。** 若 $(G_1,G_2)$ 是两个相关系数为 $r$ 的标准正态变量，则
$$
 \operatorname{Cov}({\bf1}_{G_1>0},{\bf1}_{G_2>0})
       =\frac{\arcsin r}{2\pi}.
 \tag{37.9}
$$
所以
$$
 \operatorname{Var}(A_0)=\frac1{4\pi}\int_{-1}^1\arcsin \rho(t)\,dt .
 \tag{37.10}
$$

**证明。** 对独立标准正态 $G,H$，令 $G_1=G,G_2=rG+\sqrt{1-r^2}H$。在 $(G,H)$ 平面，其辐角均匀。两个正半平面的内法向夹角为 $\arccos r$，相交扇区的角宽 $\pi-\arccos r$，所以联合为正的概率为 $(\pi-\arccos r)/(2\pi)=1/4+\arcsin r/(2\pi)$。减去边际概率乘积 $1/4$ 即得；$r=\pm1$ 的退化情况可直接检查。将所得协方差对两方向归一面积积分，用上一节的内积均匀分布即得 (37.10)。证毕。

**例题 37.4（纯奇角阶）。** 若所有非零 $C_\ell$ 的 $\ell$ 均为奇数，则 $Y_{\ell m}(-n)=(-1)^\ell Y_{\ell m}(n)$ 给 $Z(-n)=-Z(n)$ 对每个样本成立。零等值集几乎必然面积为零，故逐样本正区域与负区域在对径映射下等面积，$A_0=1/2$ 几乎必然成立。因此尽管场值沿每个固定方向都非退化随机，零超阈面积完全没有随机波动。由 (37.1)，$\rho(-t)=-\rho(t)$，所以 (37.10) 的积分也精确为零。

若包含偶角阶或零角阶，这种逐样本对径反对称一般不存在。对任意阈值 $a$，另一个普遍关系是场的整体符号翻转不变性：$A_a$ 与 $1-A_{-a}$ 同分布。它只给分布上的对称关系，不意味着某个样本自身满足 $A_0=1/2$。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 直接用测度积分计算两个阈值 $a<b$ 的平均面积差 $\mathbb E(A_a-A_b)$，并说明它等于什么单点 Gaussian 概率。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 若 $p_0=1/4,p_2=3/4$，求 $b_1,b_2$，并对 $a=1$ 求 (37.8) 的显式方差下界。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对纯三阶的球谐场，证明 $A_0$ 几乎必然为确定的 $1/2$；但对于 $a\ne0$，用 (37.8) 给出正的方差下界。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 令 $a=0$，由 Hermite 多项式的奇偶性说明 (37.6) 中所有偶数编号 $k$ 的系数为零，再解释奇角阶模型中所有保留的 $b_k$ 也为零。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 若全部角谱只在零阶（$\rho(t)=1$），则标准化场是全空间共享一个标准正态值。求 $A_a$ 的分布与方差，利用 (37.6) 和 (37.10)（后者取 $a=0$）分别核对。

</div>
