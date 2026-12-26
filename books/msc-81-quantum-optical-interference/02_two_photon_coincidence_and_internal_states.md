# 第二章　双光子重合与内态的可辨识性

让两个输入路径各有一个光子。若末态计数显示每路各有一个，可能是两个光子都经过了矩阵的对角项，也可能是两者都经过了非对角项。计数结果相同，并不保证两个过程留下的内态也相同。若内态重叠，就要先叠加振幅再计算概率。

因此必须同时描述路径和那些不被计数读取的自由度。把重合事件投影到每个输出恰有一光子的子空间以后，两种过程之间的交叉项恰好由交换输入内态的重叠控制。

## 2.1 在两条路径之外保留内态

令 $\mathcal I$ 为非零有限维复 Hilbert 空间，称为内态空间。单光子空间为 $K\otimes\mathcal I$，路径分束变换是 $B_\eta\otimes I_{\mathcal I}$。它在内态上取恒等算子。第一章的逐扇区酉提升证明也适用于这里的一粒子空间。对 $\psi\in\mathcal I$，写 $a_j^\dagger(\psi)=a^\dagger(e_j\otimes\psi)$，输出用 $c^\dagger(\psi),d^\dagger(\psi)$ 分别指第一、第二路径的创建算子。计数只读取两个路径各占几个光子，对内态不作分辨。

在恰有两个光子的 Fock 扇区，令 $\mathcal H_{11}$ 为每条路径恰有一个光子的子空间。映射
$$
W\colon \mathcal I\otimes\mathcal I\longrightarrow\mathcal H_{11},
\qquad W(\psi\otimes\phi)=c^\dagger(\psi)d^\dagger(\phi)|0\rangle
$$
是酉同构。确实，右边是对 $(e_1\otimes\psi)\otimes(e_2\otimes\phi)$ 和它的交换向量求和再除以 $\sqrt2$。两个顺序的路径子空间在未对称的张量积中正交，因此对两个简单张量，像的内积等于输入内积的乘积。取内态空间的正交基，得到张成 $\mathcal H_{11}$ 的正交归一组，故 $W$ 满射。输入空间的每路一光子扇区使用同一同构，只需把 $c,d$ 改成 $a_1,a_2$。

记 $S\colon\mathcal I\otimes\mathcal I\to\mathcal I\otimes\mathcal I$ 为交换算子，$S(\psi\otimes\phi)=\phi\otimes\psi$。交换规则从简单张量线性延拓，保内积，并满足 $S^*=S$、$S^2=I$。

## 2.2 纯态的重合概率

**定理 2.1（任意纯内态重叠）。** 从两条路径分别输入单位内态 $\psi,\phi\in\mathcal I$ 的一个光子。令 $T=\eta$、$R=1-\eta$、$\gamma=\langle\psi,\phi\rangle$。经 $B_\eta\otimes I_{\mathcal I}$ 的 Fock 提升后，三个占据数的概率为
$$
p_{11}=T^2+R^2-2TR|\gamma|^2,\qquad
p_{20}=p_{02}=TR(1+|\gamma|^2).
$$

**证明。** 记 $t=\sqrt T,r=\sqrt R$。输入 $a_1^\dagger(\psi)a_2^\dagger(\phi)|0\rangle$ 的归一化来自上一节的等距识别。应用命题 1.1 的创建算子公式，它被送到
$$
\bigl(t c^\dagger(\psi)+r d^\dagger(\psi)\bigr)
\bigl(r c^\dagger(\phi)-t d^\dagger(\phi)\bigr)|0\rangle.
$$
创建算子在有限粒子域上可交换。保留各路径恰好一个创建算子的项，重合向量为 $W[-T(\psi\otimes\phi)+R(\phi\otimes\psi)]$。由于 $W$ 等距，且 $\langle\psi\otimes\phi,\phi\otimes\psi\rangle=|\gamma|^2$，平方范数为所给 $p_{11}$。其余两项分别为 $tr c^\dagger(\psi)c^\dagger(\phi)|0\rangle$ 和 $-tr d^\dagger(\psi)d^\dagger(\phi)|0\rangle$。每个同路径的两光子向量在内态的表示为 $(\psi\otimes\phi+\phi\otimes\psi)/\sqrt2$，平方范数为 $1+|\gamma|^2$。这给出 $p_{20},p_{02}$。三扇区正交，且三项概率之和为 $(T+R)^2=1$。$\square$

只有当分束均衡且 $\psi,\phi$ 仅相差整体相位时，重合概率才为零。均衡点的这种重合消失是 Hong–Ou–Mandel 干涉。若内态正交，交叉项为零，重合概率等于两个对应概率的和 $T^2+R^2$。例如取正交单位向量 $f,g$，令 $\psi=f$、$\phi=(3f+4\mathrm e^{\mathrm i\alpha}g)/5$，则 $|\gamma|^2=9/25$，与 $\alpha$ 无关。在均衡分束下 $p_{11}=8/25$，两项同路概率各为 $17/50$。

这个公式也适用于同一透射和反射概率的其他两模酉相位约定。对一般矩阵 $U$，重合向量的两项系数为 $U_{11}U_{22}$ 和 $U_{21}U_{12}$。两列的正交性给出
$$
\overline{U_{11}U_{22}}\,U_{21}U_{12}=-|U_{21}U_{22}|^2.
$$
两行、两列的归一化又使 $|U_{11}|^2=|U_{22}|^2=T$，$|U_{12}|^2=|U_{21}|^2=R$。所以重合的交叉实部恒为 $-TR|\gamma|^2$。

## 2.3 内态混合和内态关联

对每个输入路径各有一个光子的态，把两粒子内态写作 $\varrho$，即 $\mathcal I\otimes\mathcal I$ 上正半定、迹一的密度矩阵。它可以通过 $W$ 识别为相应输入 Fock 扇区的密度矩阵。定理证明中重合投影给出的算子 $-TI+RS$ 对简单张量成立，故由线性性对全空间成立。使用 Born 规则与 $S^*=S$、$S^2=I$，得到
$$
p_{11}=\operatorname{Tr}\bigl[\varrho\bigl((T^2+R^2)I-2TRS\bigr)\bigr]
=T^2+R^2-2TR\operatorname{Tr}(\varrho S).
$$
若内态独立，$\varrho=\rho\otimes\sigma$，则 $\operatorname{Tr}[(\rho\otimes\sigma)S]=\operatorname{Tr}(\rho\sigma)$。例如取内态正交基 $f_i$，交换算子将 $f_i\otimes f_j$ 送往 $f_j\otimes f_i$，所以左迹为 $\sum_{ij} \langle f_i,\rho f_j\rangle\langle f_j,\sigma f_i\rangle$，等于右迹。对两个纯态投影，迹恰好为前面的 $|\gamma|^2$。

若输入内态有相关，只看两个约化态就可能算错重合概率。取正交单位向量 $f,g$ 组成的二维内态例子，令共同内态为纯态 $(f\otimes g-g\otimes f)/\sqrt2$。它的两个约化态都是二维单位矩阵的一半，但它是 $S$ 的 $-1$ 特征态，重合概率为 $(T+R)^2=1$。若改成这两个约化态的独立乘积，则交换期望为 $1/2$，在均衡分束时重合概率为 $1/4$。反对称的是带路径标签的内态张量，经过 $W$ 后，包含路径与内态的整体光子向量依然处在玻色对称空间。

## 练习

<div data-mb-exercise="optical-pure-overlap-numbers">

**练习 2.1.** 取正交单位向量 $f,g$。两输入内态为 $f$ 和 $(\sqrt3 f+\mathrm e^{\mathrm i\alpha}g)/2$。对均衡分束计算三个输出概率，并指出为什么 $\alpha$ 改变不影响这些计数。

</div>

<div data-mb-exercise="optical-unbalanced-distinguishable-and-identical">

**练习 2.2.** 取 $T=3/4$，比较两输入内态相同与正交时的三个输出计数概率。在相同内态下为何仍有重合？

</div>

<div data-mb-exercise="optical-coincidence-overlap-not-state">

**练习 2.3.** 两路径各输入一个纯态光子，均衡分束测得重合概率为 $1/5$。求对应的内态重叠模平方，并构造两种在同一第一输入 $f$ 下给出该概率、但第二输入不是同一条射线的内态。

</div>

<div data-mb-exercise="optical-classical-correlations-vs-product">

**练习 2.4.** 以内态正交基 $f,g$ 表示 $\rho=\operatorname{diag}(3/4,1/4)$、$\sigma=\operatorname{diag}(1/4,3/4)$。对均衡分束计算独立输入 $\rho\otimes\sigma$ 的重合概率。再取共同内态为以 $3/4$ 权重取 $f\otimes g$、以 $1/4$ 权重取 $g\otimes f$ 的统计混合，核对两路径的约化密度矩阵与前者相同，并计算其重合概率。

</div>

<div data-mb-exercise="optical-two-photons-enter-same-path">

**练习 2.5.** 两个单位内态 $\psi,\phi$ 的光子都输入路径一。将 $a_1^\dagger(\psi)a_1^\dagger(\phi)|0\rangle$ 归一化，求经 $B_\eta$ 后的重合概率。说明它是否依赖 $|\langle\psi,\phi\rangle|^2$。

</div>
