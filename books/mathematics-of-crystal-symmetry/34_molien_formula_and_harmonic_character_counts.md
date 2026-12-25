# 第三十四章　从群元素的特征值一次清点所有次数的不变量

第十八、十九章用显式的立方多项式生成元清点允许的角度模式。对于别的有限点群，代数生成元可能不易直接找到，却仍可先回答一个更基本的问题：每个次数到底允许多少独立的多项式？本章证明 Molien 公式，再把它与已经建立的径向分离联系起来。这样，只需要各群元素的线性作用，就可以确定所有次数层的维数；它回答的是线性维数，不自动给出乘法生成元。

## 34.1　有限群平均截取不变部分

设 $G$ 是作用在 $\mathbb R^d$ 上的有限正交矩阵群，$\mathcal P_k$ 为实 $k$ 次齐次多项式空间，约定 $\mathcal P_0=\mathbb R$。作用记为
$$
 (\rho_k(g)p)(x)=p(g^{-1}x).
$$
逆矩阵保证 $\rho_k(gh)=\rho_k(g)\rho_k(h)$。不变空间 $\mathcal P_k^G$ 是所有 $\rho_k(g)$ 的公共固定空间。

**引理 34.1（Reynolds 投影）。** 线性算子
$$
 R_k=\frac1{|G|}\sum_{g\in G}\rho_k(g)
 \tag{34.1}
$$
是到 $\mathcal P_k^G$ 的投影；特别地 $\dim\mathcal P_k^G=\operatorname{tr}R_k$。

**证明。** 对任何 $h\in G$，左乘 $h$ 使所有群元素重新排列，故 $\rho_k(h)R_k=R_k$，说明像包含于固定空间。反之若 $p$ 不变，则每个平均项都是 $p$，所以 $R_kp=p$。因此 $\operatorname{im}R_k=\mathcal P_k^G$ 且 $R_k^2=R_k$。投影的最小多项式整除 $t(t-1)$，可分解为特征值零、一两部分，其迹正等于像维数。证毕。

这个证明并未要求先得到不变基；只要能分别计算每个 $\rho_k(g)$ 的迹，平均即可。

## 34.2　一个矩阵所有齐次幂的迹

定义 Hilbert 级数
$$
 M_G(t)=\sum_{k=0}^{\infty}(\dim\mathcal P_k^G)t^k .
$$
这里的 $t$ 可以仅当形式变量；在 $|t|<1$ 也可理解为收敛解析函数。

**定理 34.2（Molien 公式）。** 上述有限正交群的实多项式不变代数的 Hilbert 级数满足
$$
 M_G(t)=\frac1{|G|}\sum_{g\in G}\frac1{\det(I-tg)}.
 \tag{34.2}
$$

**证明。** 将 $\mathcal P_k$ 复化并不改变固定空间维数或迹：因为所有矩阵为实，复固定向量的实部和虚部分别固定，复空间恰为实固定空间的复化。对任意 $g$，它有有限阶，故其最小多项式整除某个 $z^N-1$，在复数域可对角化。其作用在一次多项式上的特征值是 $g^{-1}$ 的特征值（转置不改变谱）。因为 $g$ 正交，$g^{-1}=g^{\mathsf T}$，这些特征值作为多重集合与 $g$ 的特征值相同，记为 $\lambda_1,\ldots,\lambda_d$。取对应的一次特征多项式作为新坐标，则其齐次单项式是 $\rho_k(g)$ 的特征基，特征值为 $\prod_i\lambda_i^{\alpha_i}$，其中 $\alpha_i\ge0,\sum_i\alpha_i=k$。所以
$$
 \sum_{k\ge0}t^k\operatorname{tr}\rho_k(g)
 =\prod_{i=1}^d\left(\sum_{\alpha_i\ge0}(t\lambda_i)^{\alpha_i}\right)
 =\frac1{\prod_i(1-t\lambda_i)}
 =\frac1{\det(I-tg)}.
$$
将引理34.1的迹表达逐次代入 $M_G$，交换有限群求和与形式级数，便得到 (34.2)。证毕。

例如正交矩阵的一个二维转动块有特征值 $e^{\pm\mathrm i\theta}$，其分母贡献为 $1-2t\cos\theta+t^2$；一维固定或翻号方向的贡献分别为 $1-t$、$1+t$。因此公式可全程用实多项式进行计算。

## 34.3　带有符号变换规律的次数层

除固定不变外，还可能要求一个量在镜映时变号。设 $\epsilon:G\to\{1,-1\}$ 是群同态，记
$$
 \mathcal P_k^{G,\epsilon}=\{p:\rho_k(g)p=\epsilon(g)p,\ g\in G\}.
$$

**推论 34.3（符号加权的 Molien 公式）。**
$$
 M_{G,\epsilon}(t)=\sum_{k\ge0}t^k\dim\mathcal P_k^{G,\epsilon}
 =\frac1{|G|}\sum_{g\in G}\frac{\epsilon(g)}{\det(I-tg)}.
 \tag{34.3}
$$

**证明。** 用 $R_{k,\epsilon}=|G|^{-1}\sum_g\epsilon(g)\rho_k(g)$ 替代普通投影。由于 $\epsilon$ 为同态且 $\epsilon(h)^{-1}=\epsilon(h)$，重新排列群元素得 $\rho_k(h)R_{k,\epsilon}=\epsilon(h)R_{k,\epsilon}$。若 $p$ 属于指定符号空间，则每个 $\epsilon(g)\rho_k(g)p=p$，故该算子在指定空间恒等。它因而是相应投影。按定理34.2逐个次数求迹即得。证毕。

若 $\epsilon$ 非平凡，其核 $G_0$ 是指数二子群。每个 $G_0$ 不变层都可以由任一 $h\in G\setminus G_0$ 的作用分解成正、负两部分：在该层 $\rho_k(h)^2=I$，且 $G_0$ 正规保证该层在 $h$ 下稳定。正部分恰为全群不变量，负部分恰为符号空间。因此
$$
 M_{G_0}(t)=M_G(t)+M_{G,\epsilon}(t),
 \tag{34.4}
$$
也可直接比较 (34.2) 和 (34.3)：不在核内的两项相消，核内各项加倍。

## 34.4　调和角度模式的级数和三维转动计数

记 $r^2=\sum_{j=1}^d x_j^2$，$\mathcal H_k$ 为 $k$ 次齐次调和多项式。第十九章用单项式阶乘内积证明了 Fischer 分解：乘 $r^2$ 与 Laplace 算子互为伴随，从而
$\mathcal P_k=\mathcal H_k\oplus r^2\mathcal P_{k-2}$。
这个证明在任何有限维数都一样。两项对正交群的作用都稳定，故取不变层（或符号层）后仍是直和。于是得到
$$
 A_{G,\epsilon}(t)
 :=\sum_{k\ge0}t^k\dim\mathcal H_k^{G,\epsilon}
 =(1-t^2)M_{G,\epsilon}(t).
 \tag{34.5}
$$
取平凡 $\epsilon$ 即给通常的不变角度模式。这里每一项为球面上该阶的新调和函数的维数，旧的径向倍数不会再次计入。

**命题 34.4（三维转动的调和字符）。** 若 $g\in SO(3)$ 的转角为 $\theta$，则其在 $k$ 次调和多项式上的迹为
$$
 \operatorname{tr}\rho_k(g)|_{\mathcal H_k}
 =\sum_{j=-k}^k e^{\mathrm i j\theta}
 =1+2\sum_{j=1}^k\cos(j\theta).
 \tag{34.6}
$$
尤其恒等转动的迹为 $2k+1$。

**证明。** 三维转动特征值为 $1,e^{\pm\mathrm i\theta}$。由于 Fischer 分解与作用相容，调和部分的迹级数为
$$
 \frac{1-t^2}{(1-t)(1-te^{\mathrm i\theta})(1-te^{-\mathrm i\theta})}
 =\frac{1+t}{(1-te^{\mathrm i\theta})(1-te^{-\mathrm i\theta})}.
$$
分母的 $t^k$ 系数为 $e^{-\mathrm i k\theta},e^{-\mathrm i(k-2)\theta},\ldots,e^{\mathrm i k\theta}$ 之和；乘 $1+t$ 将相邻的另一奇偶性指数填进来，恰得到从 $-k$ 到 $k$ 的全部整数指数。若 $k=0$ 第二项贡献零，也成立。证毕。

因此有限三维旋转群的 $k$ 次新角度维数可直接把 (34.6) 在群内平均。对绕同一轴转动的 $m$ 元循环群，根单位求和只保留 $m$ 的整数倍指数，得到 $1+2\lfloor k/m\rfloor$。这与平面旋转谐波的计数不同：三维每阶都有一个轴对称模式，而纯平面调和多项式每个正次数只有余弦和正弦两类。

## 34.5　维数公式与不变代数的结构

若已证明某个不变代数恰为独立齐次生成元 $f_1,\ldots,f_s$ 的多项式环，且生成元次数分别为 $d_i$，则其 Hilbert 级数为 $\prod_i(1-t^{d_i})^{-1}$；这是因为每个不同的生成元单项式都唯一，在次数层当中构成一组基。反过来，单凭某个级数恰写成这样的分式，尚不构成具体生成元存在及代数无关的证明。利用 Molien 公式得到次数维数以后，仍需构造多项式并证明其生成关系和线性无关性。下一章将对四面体群完成这个过程，并比较旋转群与包含镜映的完整群。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　中心反演。** 在三维取 $G=\{I,-I\}$。用 (34.2) 证明奇次不变量为零，偶次不变量维数为 $\binom{k+2}{2}$。求每个次数的新调和模式维数。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　二重轴。** 令 $G=\{I,\operatorname{diag}(-1,-1,1)\}$。求 Molien 级数，展开至二次，写出二次不变量的一组基及其调和部分维数。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　六重轴。** 对三维绕 $z$ 轴的六元纯旋转群，利用 (34.6) 求 $k=0,5,6,11,12$ 时的新调和模式维数，解释六次新增的两种指标与角度频率的对应。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　单镜映下的奇多项式。** 令 $G$ 由 $x_1\mapsto-x_1$ 生成，其他坐标固定，$\epsilon$ 为非平凡符号同态。求 (34.2)、(34.3) 两个级数，证明带符号空间由 $x_1$ 乘一般不变量得到。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　平面二面体。** 在平面上考虑 $m\ge3$ 元旋转群与反射 $x_2\mapsto-x_2$ 生成的 $2m$ 元二面体群。用 $z=x_1+\mathrm i x_2,\bar z=x_1-\mathrm i x_2$ 的单项式证明旋转群的 Hilbert 级数为 $(1+t^m)/((1-t^2)(1-t^m))$，并求全二面体群的新调和模式各阶维数。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
