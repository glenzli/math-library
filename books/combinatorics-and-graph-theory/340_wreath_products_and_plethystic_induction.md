# 第三百四十章　花环积、诱导表示与 Plethysm 的 Schur 正性：为什么分块排列的二层循环结构会产生复合代入？

上一章通过 Schur 函子的复合解释了 plethysm 的权重字母表含义。要将它明确转化为某个对称群表示的特征标，可以把 $ab$ 个标签分为 $b$ 个大小为 $a$ 的块，同时允许块内排列与块间排列。保持该分块结构的排列群是花环积 $S_a\wr S_b$。它的循环结构由「先绕一圈块，再在原块内部继续循环」决定。通过直接计算花环积表示的迹并对整个群求平均，本章将证明诱导到 $S_{ab}$ 后的 Frobenius 特征映射恰对应 plethysm，并给出任意 Schur 复合系数的非负整数性。

## 340.1 分块排列的花环积群

令 $a,b\ge1$。把 $ab$ 个标签写成
$$
 (i,j),\qquad 1\le i\le b,\quad 1\le j\le a,
$$
其中 $i$ 是块编号、$j$ 是块内编号。保持这一分块系统（允许不同块互换）的置换群由如下数据唯一描述：
$$
 (g_1,\ldots,g_b;\sigma),\qquad
 g_i\in S_a,\quad\sigma\in S_b.
$$
对应作用为
$$
 (i,j)\longmapsto(\sigma(i),g_i(j)).
 \tag{340.1}
$$
它是花环积 $S_a\wr S_b=S_a^b\rtimes S_b$，作为 $S_{ab}$ 的一个子群，阶为 $(a!)^b b!$。这里选用块内排列 $g_i$ 按起始块编号的约定；复合两个群元素时，内排列按块间排列重排，因此并不是简单的两个群的直积。

设 $\sigma$ 含一个长度 $r$ 的循环 $i_1\mapsto i_2\mapsto\cdots\mapsto i_r\mapsto i_1$。在原始块 $i_1$ 内定义
$$
 h_c=g_{i_r}\cdots g_{i_2}g_{i_1}\in S_a.
 \tag{340.2}
$$
改变该块循环的起始块只会将这个乘积作共轭，故其循环型与起点选择无关。

**引理。** 若 $\gamma$ 是 $h_c$ 的循环型，则花环积元素在这些 $r$ 个块的标签上的循环型恰为 $r\gamma$，即将 $\gamma$ 的所有部件长度乘 $r$。

**证明。** 从标签 $(i_1,j)$ 出发，经过恰 $r$ 步之后重新回到块 $i_1$，其块内标签变成 $h_c(j)$。若 $j$ 属于 $h_c$ 的长度 $k$ 的循环，首次回到 $(i_1,j)$ 就需 $rk$ 步：任何回到原块的时刻必须是 $r$ 的整数倍，而第一次回到原块内原标签需要 $k$ 次这样的绕行。由此该 $h_c$ 循环在整个分块排列中给出一个长度 $rk$ 的循环。其经过的标签覆盖这些 $r$ 个块中对应的 $rk$ 个标签，不同的 $h_c$ 循环给不同的全局循环，故得到整个循环型。证毕。

例如 $a=b=2$，若 $\sigma=(12)$ 交换两个块，而 $g_1$ 是换位、$g_2$ 为恒等，则 $h_c=g_2g_1$ 是一个二循环，整个四标签排列为一个四循环。若两个 $g_i$ 都是换位，则 $h_c$ 是恒等，整个排列变成两个二循环。

## 340.2 花环积上的自然张量表示与迹

设 $U$ 为 $S_a$ 的有限维复表示，特征标为 $g$；设 $W$ 为 $S_b$ 的有限维复表示，特征标为 $f$。考虑 $U^{\otimes b}\otimes W$。花环积元素 $(g_1,\ldots,g_b;\sigma)$ 同时在每个张量因子上施加其块内排列，再按 $\sigma$ 重排张量因子，并在 $W$ 上直接施加 $\sigma$。更具体地，输入简单张量 $u_1\otimes\cdots\otimes u_b\otimes w$，输出在第 $\sigma(i)$ 个位置的 $U$ 因子为 $g_i u_i$，最后的 $W$ 因子为 $\sigma w$。根据式 (340.1) 的群乘法，这确实给出花环积的群作用。

**引理（循环张量迹）。** 该表示在上述花环积元素上的特征标为
$$
 f(\sigma)\prod_{c\text{ 为 }\sigma\text{ 的循环}}g(h_c).
 \tag{340.3}
$$

**证明。** $W$ 因子的迹即 $f(\sigma)$。其余张量因子的线性作用按 $\sigma$ 的不同循环互相独立，可以分开求迹。对于一个循环 $c=(i_1,\ldots,i_r)$，在每个 $U$ 上选同一组基，并将相应矩阵记为 $G_1,\ldots,G_r$。取张量算子的迹，需要输出每个位置的基指标等于该位置的输入基指标。因此该循环贡献
$$
 \sum_{j_1,\ldots,j_r}
   (G_1)_{j_2,j_1}(G_2)_{j_3,j_2}\cdots(G_r)_{j_1,j_r}
   =\operatorname{tr}(G_r\cdots G_1).
$$
右侧正是 $g(h_c)$。不同循环使用不同的指标组，乘积的迹对它们独立求和，所以相乘得到式 (340.3)。证毕。

这条公式是上一章应用同一个矩阵的同步张量迹公式的推广；这里每块允许不同的群元素，因此在绕回原块时产生了矩阵乘积。

## 340.3 诱导到对称群的类平均公式

设一般有限子群 $H\le S_n$，其表示的特征标为 $\theta$。由诱导特征标的陪集迹公式（第 331 章），
$$
 \chi_{\operatorname{Ind}_H^{S_n}\theta}(\pi)
 =\frac1{|H|}\sum_{\substack{x\in S_n\\x^{-1}\pi x\in H}}
     \theta(x^{-1}\pi x).
$$
这里使用全体 $x$ 而非固定陪集代表，所以由 $|H|$ 除去重复。将[第 331 章的 Frobenius 特征映射](331_frobenius_characteristic_and_induction_product.md)写成对所有排列的平均，
$$
 \operatorname{ch}_n(\chi)
 =\frac1{n!}\sum_{\pi\in S_n}\chi(\pi)p_{\operatorname{type}(\pi)},
$$
这与按循环型分组的式 (331.2) 完全等价。

**引理。** 诱导特征标的特征映射可直接通过子群上的平均求出：
$$
 \operatorname{ch}_n(\operatorname{Ind}_H^{S_n}\theta)
 =\frac1{|H|}\sum_{h\in H}\theta(h)p_{\operatorname{type}(h)}.
 \tag{340.4}
$$

**证明。** 将上一诱导公式代入对 $S_n$ 的平均，并在双重求和中作变量替换 $h=x^{-1}\pi x$。对每个 $x\in S_n$ 及 $h\in H$，恰有唯一的 $\pi=xhx^{-1}$；又由共轭不改变循环型，$p_{\operatorname{type}(\pi)}=p_{\operatorname{type}(h)}$。于是内项完全不依赖 $x$，对其 $n!$ 个选择求和并消去分母即得式 (340.4)。证毕。

## 340.4 花环积诱导的 Frobenius 像等于 plethysm

记
$$
 F=\operatorname{ch}_b(f),\qquad G=\operatorname{ch}_a(g)
$$
为两个原表示的 Frobenius 特征。考虑花环积上的表示 $U^{\otimes b}\otimes W$，再将其诱导至 $S_{ab}$。

**定理（花环积诱导与 plethysm）。**
$$
 \operatorname{ch}_{ab}
 \left(\operatorname{Ind}_{S_a\wr S_b}^{S_{ab}}
          (U^{\otimes b}\otimes W)\right)
 =F[G].
 \tag{340.5}
$$

**证明。** 由式 (340.4)、循环型引理及迹公式，诱导特征映射恰为
$$
 \frac1{(a!)^b b!}
 \sum_{\sigma\in S_b}\sum_{(g_1,\ldots,g_b)\in S_a^b}
 f(\sigma)\prod_{c}
       g(h_c)p_{|c|\operatorname{type}(h_c)},
 \tag{340.6}
$$
其中 $c$ 遍历 $\sigma$ 的各个循环，$|c|$ 为其长度，$h_c$ 为式 (340.2) 的块内乘积。

固定 $\sigma$，对任一长度 $r$ 的循环，考察构成其乘积 $h_c$ 的 $r$ 个块内群元素。在 $S_a^r$ 中，固定任意所需的乘积 $h\in S_a$，前 $r-1$ 个元素可以任意选择，最后一个由群乘积唯一确定，因此恰有 $(a!)^{r-1}$ 组选择。把这一计数与相应的 $(a!)^r$ 归一因子合并，循环 $c$ 的平均贡献为
$$
 \frac1{a!}\sum_{h\in S_a}
        g(h)p_{r\operatorname{type}(h)}
 =\psi_r(G)=p_r[G],
 \tag{340.7}
$$
最后两步使用 Frobenius 映射的全群平均表达及第 339 章对 $\psi_r$ 和复合代入的定义。不同块循环使用互不相交的 $g_i$，可以独立平均。若 $\sigma$ 的循环型为 $\rho=(\rho_1,\ldots,\rho_\ell)$，全部循环贡献相乘恰为
$$
 \prod_{j=1}^\ell p_{\rho_j}[G]=p_\rho[G].
$$
所以式 (340.6) 化简为
$$
 \frac1{b!}\sum_{\sigma\in S_b}
    f(\sigma)p_{\operatorname{type}(\sigma)}[G]
 =\left(\operatorname{ch}_b(f)\right)[G]
 =F[G].
$$
倒数第二步利用复合代入对外函数线性。证毕。

这一证明同时解释了 plethysm 中把幂和下标乘 $r$ 的几何来源：标签随块间排列绕行 $r$ 步之后才进行一次原块内的循环动作，因而每个内层循环的长度都乘上外层循环的长度 $r$。

## 340.5 Schur 正性与维数检验

若 $U=V^\mu$、$W=V^\lambda$ 分别是 $S_a$、$S_b$ 的不可约表示，则由第 332 章 Schur 特征标的识别，
$$
 G=s_\mu,\qquad F=s_\lambda.
$$
诱导得到的是 $S_{ab}$ 的真正有限维复表示；由半单性与不可约特征标的 Schur 识别，定理 (340.5) 给
$$
 s_\lambda[s_\mu]
 =\sum_{\nu\vdash ab}a_{\lambda\mu}^{\nu}s_\nu,
 \qquad a_{\lambda\mu}^{\nu}\in\mathbb Z_{\ge0}.
 \tag{340.8}
$$
这些系数确为诱导表示中各不可约表示的重数。注意，尽管式 (340.5) 解释了系数非负，它没有给出类似 Littlewood–Richardson 规则那样统一、直接的非负格词表计数公式。

维数提供一种独立核对。给定 $U$、$W$ 的维数分别为 $f^\mu,f^\lambda$，花环积表示维数为 $(f^\mu)^b f^\lambda$，从子群诱导到 $S_{ab}$ 的维数要乘子群指数 $(ab)!/((a!)^b b!)$，故
$$
 \sum_{\nu\vdash ab}a_{\lambda\mu}^{\nu}f^\nu
 =\frac{(ab)!}{(a!)^b b!}(f^\mu)^b f^\lambda.
 \tag{340.9}
$$
例如 $a=b=2$，花环积是 $S_4$ 的一个八阶子群，其平凡表示诱导后维数三。由式 (340.5)，该表示对应 $s_{(2)}[s_{(2)}]=h_2[h_2]$；第 339 章算得它等于 $s_{(4)}+s_{(2,2)}$，两个不可约维数分别一、二，合计三。

进一步，若在块内取符号表示、块间取平凡表示，则特征映射为 $h_2[e_2]=s_{(2,2)}+s_{(1^4)}$。若反过来在块内取平凡表示、块间取符号表示，则为 $e_2[h_2]=s_{(3,1)}$。此时诱导总维数仍各为三，但不可约分解不同，这再次说明外层与内层角色不可互换。

## 习题

<div data-mb-exercise="ch340-ex01">

对 $a=b=2$，计算花环积 $S_2\wr S_2$ 在 $S_4$ 中的阶和指数。若块内与块间都取平凡表示，写出诱导表示的 Frobenius 特征及不可约分解，并核对维数。

</div>

<div data-mb-exercise="ch340-ex02">

对两个大小为二的块，取块排列 $\sigma=(12)$。分别在 $g_1=(12),g_2=\operatorname{id}$ 和 $g_1=g_2=(12)$ 时，利用块循环乘积公式写出全局排列的循环型，并直接列出其标签循环作核对。

</div>

<div data-mb-exercise="ch340-ex03">

在 $a=b=2$ 时，分别取块内符号表示与块间平凡表示，或块内平凡表示与块间符号表示。由式 (340.5) 及第 339 章的复合展开写出两个诱导表示的不可约分解，并解释为什么它们维数相同却不等价。

</div>

<div data-mb-exercise="ch340-ex04">

分别在 $a=1$、$b=1$ 的情形说明花环积自然同构于哪个对称群。由式 (340.5) 推出 $F[p_1]=F$ 和 $p_1[G]=G$。

</div>

<div data-mb-exercise="ch340-ex05">

令内层形状 $\mu=(2,1)$、外层形状 $\lambda=(2)$，所以 $a=3,b=2$。计算式 (340.9) 的右侧。若某个候选 Schur 复合展开给诱导总维数七十五，是否可能正确？解释此检验为何只能给必要条件。

</div>
