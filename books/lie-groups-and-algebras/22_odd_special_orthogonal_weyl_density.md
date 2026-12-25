# 第二十二章　奇维旋转的固定轴，怎样改写特征角的密度

三维旋转总有一根固定轴，五维旋转通常还在固定轴的正交补里留下两张旋转平面。乍看只要分别给这两个平面挑角度，便能得到均匀的旋转；真正均匀的是群上的体积，它还要算清有多少种办法改变旋转平面而不改变角度。当两个平面的转角接近时，换平面的动作变得难以识别；当一个转角接近零时，它又会与固定轴混在一起。两种现象在 Jacobian 中留下不同的因子。

## 22.1　有序旋转平面如何给出坐标

令 $G=\mathrm{SO}(2m+1)$，$m\ge1$，取
$$
 R(\theta)=
 \begin{pmatrix}\cos\theta&-\sin\theta\\
                  \sin\theta&\cos\theta\end{pmatrix},
 \qquad
 t(\theta)=\operatorname{diag}\bigl(R(\theta_1),\ldots,R(\theta_m),1\bigr).
\tag{22.1}
$$
这些块对角矩阵构成环面 $T$；每一角按 $2\pi$ 取模。由实正交矩阵的谱分解，任何 $g\in G$ 都共轭到其中之一。具体地，非实特征值成共轭对，对应相互正交的实旋转平面；特征值 $-1$ 的实方向成对，因为行列式为一。把 $-1$ 方向配成角 $\pi$ 的平面，把多余的 $+1$ 方向配成角零的平面，便可留一根固定轴。若这组基定向不对，把固定轴反向即可。

将所有角与 $0,\pi$ 都不同、且各 $\cos\theta_j$ 互异的环面点称为本章的**一般位置**。此时固定轴和各实旋转平面由矩阵唯一决定，平面只可能交换次序或反转定向。任意两张二维平面的交换都保持总定向；反转若干张平面若改变总定向，同时反转固定轴便能补偿。因此环面内同一个共轭类有 $2^m m!$ 个一般位置点。对其中固定的 $t$，与它交换的群元素只能在各平面内旋转，并在固定轴上为 $+1$，恰构成 $T$。所以
$$
 \Phi:G/T\times T\longrightarrow G,\qquad
 \Phi([Q],t)=QtQ^{-1}
\tag{22.2}
$$
在一般位置上有 $2^m m!$ 个原像。这里的左陪集 $[Q]=QT$ 是 $Q$ 在 $T$ 的右乘作用下的轨道。因为 $T$ 交换，换用该轨道中的任意代表都给出相同的共轭结果。我们排除的角集合包含于有限个余维一的子环面或其平移：条件是 $\theta_j$ 为 $0,\pi$ 或 $\theta_p=\pm\theta_q$ 模 $2\pi$。它们与 $G/T$ 作乘积后由光滑映射 (22.2) 送进低维集合，在群体积下为零。因此这一套坐标够用来做积分，并不要求把每个被排除的点都叫作奇异共轭类。

## 22.2　平面与平面、平面与轴各有一份 Jacobian

沿用[第十二章](12_unitary_spectral_coordinates_and_weyl_integration.md)的共轭坐标换元：在单位元用 $\langle X,Y\rangle=\tfrac12\operatorname{tr}(X^\mathsf TY)$，它在正交共轭下不变，平移后给双不变度量。令 $\mathfrak t$ 为 $T$ 的切空间，$G/T$ 的切空间用 $\mathfrak t^\perp$ 左平移；代表元的选择不影响该度量。将 $\Phi$ 的微分左搬回群单位元，角度方向保持不变，而共轭方向 $X\in\mathfrak t^\perp$ 变为 $t^{-1}Xt-X$。

把实斜对称矩阵看成 $\Lambda^2\mathbb R^{2m+1}$：$u\wedge v$ 对应 $uv^\mathsf T-vu^\mathsf T$，故 $t$ 的共轭恰是它在两个输入上的作用。在复化后，第 $p$ 张平面的两个特征值是 $e^{i\theta_p},e^{-i\theta_p}$。同一平面的两个方向作楔积给固定的一维，正是 $\mathfrak t$ 的一个方向；不同平面作楔积得到两组共轭对，其代表角为 $\theta_p-\theta_q$ 与 $\theta_p+\theta_q$。平面与固定轴作楔积则给一组角 $\theta_p$ 的共轭对。来自角 $\varphi$ 的一对的实二维行列式为 $(1-e^{i\varphi})(1-e^{-i\varphi})=|1-e^{i\varphi}|^2$。合在一起就是
$$
 J_{\mathrm B}(\theta)=
 \prod_{p<q}|1-e^{i(\theta_p-\theta_q)}|^2
             |1-e^{i(\theta_p+\theta_q)}|^2
 \prod_{p=1}^m|1-e^{i\theta_p}|^2 .
\tag{22.3}
$$

**定理 22.1（奇维特殊正交群的 Weyl 积分）。** 对连续共轭不变函数 $f$，用 $dg$ 表示归一化 Haar 测度，有
$$
 \int_G f(g)\,dg
 =\frac{1}{2^m m!}\int_{[0,2\pi)^m}
           f(t(\theta))J_{\mathrm B}(\theta)
                \prod_{p=1}^m\frac{d\theta_p}{2\pi}.
\tag{22.4}
$$

**证明。** 对一般位置应用换元公式；(22.3) 非零，因此局部换元确实成立，且 (22.2) 的每个输出在计数时出现 $2^m m!$ 次。商度量使从 $G$ 到 $G/T$ 的水平微分等距，各纤维又都是与 $T$ 等距的陪集。于是未归一化的群体积等于商体积乘环面体积：可在局部分解切空间为水平与垂直，体积元便按两部分积分。因而换成三份归一化测度时不添额外常数。共轭不变性让商坐标的积分等于一；环面角度的度量由各独立旋转块给出常体积密度，归一化后就是所示的角测度。去掉的集合是零测集，补回不改积分。$\square$

关于紧经典群的同类公式，可参阅 [Elizabeth Meckes 的 The Random Matrix Theory of the Classical Compact Groups，第 3 章](https://case.edu/artsci/math/esmeckes/Haar_book.pdf)。

## 22.3　把角度换成余弦，轴因子留在了哪一端

记 $x_p=\cos\theta_p$。配对的两个因子满足
$$
 |1-e^{i(\theta_p-\theta_q)}|^2|1-e^{i(\theta_p+\theta_q)}|^2
       =4(x_p-x_q)^2.
\tag{22.5}
$$
例如将左边写成 $4[(1-x_px_q)^2-\sin^2\theta_p\sin^2\theta_q]$ 再约掉即可。单角因子为 $2(1-x_p)$。均匀角的余弦在 $(-1,1)$ 上有密度 $1/(\pi\sqrt{1-x^2})$，因为角域的两个分支给同一个余弦。故 (22.4) 在余弦坐标上的密度为
$$
 \frac{2^{m(m-1)}}{m!\,\pi^m}
   \prod_{p<q}(x_p-x_q)^2
   \prod_{p=1}^m\frac{(1-x_p)^{1/2}}{(1+x_p)^{1/2}} .
\tag{22.6}
$$
这是全立方体上的对称密度：可把从旋转读出的无序余弦随机排列来得到有标签的向量；若强制排好序，就不能仍用这个常数。奇维中一般位置的共轭类已由无序余弦决定。

例如 $m=1$ 时取通常的转角 $\varphi\in[0,\pi]$，(22.4) 给密度 $(1-\cos\varphi)/\pi$，而不是角度均匀。用 $\operatorname{tr}g=1+2\cos\varphi$，均匀角下余弦的前两矩为 $0,1/2$，故按这个带权密度平均时迹的期望为 $1-2(1/2)=0$。

## 习题

<div data-mb-exercise="ch22-ex01">

在一张旋转平面与一根固定轴的楔积所张的实二维空间中，直接写出 $t^{-1}Xt-X$ 的矩阵，并求其行列式。不用复特征值计算。

</div>

<div data-mb-exercise="ch22-ex02">

在 $\mathrm{SO}(5)$ 中，逐类数出贡献 Jacobian 的实维数。再取两角 $(\pi/2,\pi/3)$，分别求两平面的配对因子、两份轴因子与总乘积。

</div>

<div data-mb-exercise="ch22-ex03">

取 $\mathrm{SO}(5)$ 中两角为 $\alpha,\beta$ 的一般位置点，且 $0<\alpha<\beta<\pi$。列举它在 $T$ 中的全部共轭代表（可用集合写法），并说明同一代表为什么只对应一个 $G/T$ 坐标。

</div>

<div data-mb-exercise="ch22-ex04">

从 $\mathrm{SO}(3)$ 的转角密度求 $\Pr(\varphi>\pi/2)$ 和 $\mathbb E[(\operatorname{tr}g)^2]$。

</div>

<div data-mb-exercise="ch22-ex05">

用两个独立的均匀角余弦 $X,Y$，直接核对 (22.6) 在 $m=2$ 时的总质量为一。可使用 $\mathbb EX=\mathbb EX^3=0$、$\mathbb EX^2=1/2$。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
