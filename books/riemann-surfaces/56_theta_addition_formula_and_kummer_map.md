# 第五十六章　两个 Theta 函数相乘后为何只需要二层截面，以及它怎样把相反点映到同一处

第五十四、五十五章建立了 Theta 线丛及其所有正次幂的具体截面基。本章把第一层 Theta 函数在两个对称平移点的乘积展开，得到精确二层加法公式。这个公式同时解决二层线丛是否有基点的问题，并构造复环面模反演后的射影表示；在一维，它正好实现经典的椭圆曲线二对一映射。

## 56.1 整数格的奇偶分拆

沿用 $\Omega=\Omega^T$、$\operatorname{Im}\Omega>0$、$A=\mathbb C^g/(\mathbb Z^g+\Omega\mathbb Z^g)$，令

$$
 \theta(z)=\sum_{n\in\mathbb Z^g}e^{\pi in^T\Omega n+2\pi in^Tz}.
$$

按 (55.4)，记二层截面为

$$
 \Theta_\epsilon(z)=\theta_{\epsilon,2}(z\mid\Omega)
 =\sum_{n\in\mathbb Z^g}
  e^{2\pi i(n+\epsilon/2)^T\Omega(n+\epsilon/2)
     +4\pi i(n+\epsilon/2)^Tz},\quad
 \epsilon\in\{0,1\}^g.
$$

它们是 $H^0(A,L^2)$ 的一组基。利用正定 Gaussian 估计，以上级数及下述乘积在紧集绝对一致收敛，所以可以重排两层格点。

**定理 56.1（Theta 二层加法公式）。**

$$
 \boxed{\theta(z+w)\theta(z-w)
      =\sum_{\epsilon\in\{0,1\}^g}\Theta_\epsilon(z)\Theta_\epsilon(w).}
 \tag{56.1}
$$

**证明。** 展开左边的两个格和，令原格点为 $m,n$。作变量变换 $p=(m+n)/2$、$q=(m-n)/2$。则 $p,q$ 分别属于同一半整数陪集 $\mathbb Z^g+\epsilon/2$，其中 $\epsilon$ 为 $m+n$ 模二的剩余；因为 $m-n$ 与 $m+n$ 奇偶相同。反过来两个同陪集的 $p,q$ 给出整数 $m=p+q,n=p-q$，因此这是逐陪集双射。二次型及线性项化为

$$
 m^T\Omega m+n^T\Omega n=2p^T\Omega p+2q^T\Omega q,\qquad
 m^T(z+w)+n^T(z-w)=2p^Tz+2q^Tw.
$$

于是每个 $\epsilon$ 的双格和分离成 $\Theta_\epsilon(z)\Theta_\epsilon(w)$，求和即得 (56.1)。证毕。

特别地取 $w=0$，

$$
 \theta(z)^2=\sum_\epsilon\Theta_\epsilon(0)\Theta_\epsilon(z).
 \tag{56.2}
$$

取 $z=w$ 则有 $\theta(2z)\theta(0)=\sum_\epsilon\Theta_\epsilon(z)^2$。注意在高维上 $\theta(0)$ 可能为零，相关公式依旧成立，却不能随意除以它。

## 56.2 二层线丛没有基点

固定任意 $z\in\mathbb C^g$。整函数 $\theta(z+w)$ 与 $\theta(z-w)$ 都不恒为零，因为 Theta 自身不恒为零（它有非零的零频 Fourier 系数）。它们的乘积也不是恒零整函数：两个非零全纯函数的非零开集有非空交集，由恒等原理可知。于是存在 $w$ 使左侧 (56.1) 非零，因此不可能所有 $\Theta_\epsilon(z)$ 同时为零。

这说明 $L^2$ 的完整线性系无基点，可以定义全局全纯射影映射

$$
 \mathcal K:A\longrightarrow\mathbb P^{2^g-1},\qquad
 [z]\longmapsto [\Theta_\epsilon(z)]_\epsilon .
 \tag{56.3}
$$

准周期因子对所有 $\epsilon$ 相同，故选择格提升不影响射影坐标。基点不存在保证表达式在每一点有效，并且 $\mathcal K^*\mathcal O(1)=L^2$（用截面定义的射影映射的标准线丛性质）。

另一方面，格点重标 $n\mapsto -n-\epsilon$ 给

$$
 \Theta_\epsilon(-z)=\Theta_\epsilon(z).
 \tag{56.4}
$$

因为 $-(n+\epsilon/2)=(-n-\epsilon)+\epsilon/2$。故 $\mathcal K(z)=\mathcal K(-z)$，即映射经过反演 $z\sim -z$ 的商集。该结构称为 Kummer 映射；仅凭偶性不能断定它的全部纤维恰为相反点对，尤其在复环面分解为更小的极化因子时，需要另外检查。

## 56.3 一维情形：恰为二对一映射

**定理 56.2。** 当 $g=1$，$A=\mathbb C/(\mathbb Z+\tau\mathbb Z)$ 时，$\mathcal K:A\to\mathbb P^1$ 次数恰为二，纤维集合就是反演轨道，且四个二挠点各为简单分歧点。

**证明。** 此时两个截面 $\Theta_0,\Theta_1$ 线性无关，因为它们的 Fourier 支撑分别落入偶数和奇数类。映射非恒定，且无基点。任意射影点的纤维由某个非零线性组合 $a\Theta_0+b\Theta_1$ 的零点给出。每个这样的组合仍是非零二层截面，其对数导数在实周期下不变，在虚周期 $\tau$ 下减去 $4\pi i$。采用第五十四章的辐角原理，在一个无边界零点的基本平行四边形上积分对数导数，所得零点总重数为二。因此映射次数为二。

若 $z\ne -z$ 模格，它们是两个不同纤维点，均以至少一重出现；因总重数二，纤维恰为此二点且各重一。若 $z=-z$ 模格，则为二挠点。取其附近局部坐标 $\xi$，反演作用是 $\xi\mapsto-\xi$（差一个格平移）。映射在该坐标偶，故适当目标局部坐标中的第一次非零项阶数至少二；次数二迫使该点局部度恰为二、纤维中没有其他点。四个二挠点正是

$$
 0,\quad \frac12,\quad\frac{\tau}2,\quad\frac{1+\tau}2\pmod\Lambda .
$$

它们各有分歧指数二，对应各自不同的目标分歧值（否则该纤维重数超过二），且上述非二挠点不分歧。证毕。

这也与 Riemann–Hurwitz 相符：$2g(A)-2=2(2g(\mathbb P^1)-2)+4=0$。本证明具体地找到了四个位置，而非仅数出分歧数。

## 56.4 分解环面的额外纤维

令 $g=g_1+g_2$，且 $\Omega=\operatorname{diag}(\Omega_1,\Omega_2)$。将 $z,\epsilon$ 按两个块拆分，格和直接分离：

$$
 \theta(z_1,z_2)=\theta^{(1)}(z_1)\theta^{(2)}(z_2),\qquad
 \Theta_{(\epsilon_1,\epsilon_2)}(z_1,z_2)
       =\Theta^{(1)}_{\epsilon_1}(z_1)\Theta^{(2)}_{\epsilon_2}(z_2).
 \tag{56.5}
$$

因此二层映射是两个因子各自的 Kummer 映射的 Segre 乘积（坐标为两组射影坐标的所有两两乘积）。它不仅在整体反演时不变，还分别在两个块反演时不变。若 $g_1=g_2=1$，且两个点都非二挠，则四种符号选择 $(\pm z_1,\pm z_2)$ 是四个不同点，都具有相同射影坐标；事实上 Segre 映射对射影因子对是单射，因此由定理 56.2，它们恰是完整纤维。这个例子说明一般的 Kummer 纤维描述不能省略关于极化分解或 Theta 零除子结构的额外条件。

下一章将用加法公式和不可约 Theta 零除子证明一个明确的充分条件，从而恢复相反点纤维，并进一步构造三层 Theta 截面分离任意不同点与非零切向量的证明。

## 习题

<div data-mb-exercise="ch56-ex01">

**练习 56.1。** 在 $g=1$ 的加法公式中，显式写出 $m,n$ 同奇偶与异奇偶所对应的 $(p,q)$ 陪集，并核对逆变换。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2。** 在 (56.1) 中分别令 $w=0$ 与 $z=w$，得到两个倍角公式；为什么第二式不能一般地除以 $\theta(0)$？

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3。** 只用 (55.1) 和辐角原理，证明任一非零的一维 $k$ 层截面在环面上恰有 $k$ 个零点（计重数）。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4。** 说明一维二层映射在每个二挠点局部恰为二次分歧，而对非二挠点不分歧。

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5。** 两个椭圆曲线乘积的二层 Theta 映射中，若第一个坐标为二挠点、第二个坐标不是二挠点，求该纤维中的不同点数，并解释原因。

</div>

[查看本章题解](SOLUTIONS.md#第五十六章)
