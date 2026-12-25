# 第三十三章　sinc 积分算子的一串非整数谱权重，怎样组成一个整数计数的概率分布

第二十九章通过迹和平方迹刻画有限区间带限积分算子的谱，第三十至三十二章进一步研究逐个本征分支。现在考虑另一个纯数学统计量：将每个特征值视为一个独立 Bernoulli 试验的成功概率，定义成功总次数。这个人工构造的整数计数，恰有一个由 sinc 算子的 Fredholm 行列式给出的概率生成函数。本章从谱乘积直接建立这些关系，再利用已知迹亏损的对数阶推导计数的中心极限定理。这个计数只是由算子谱定义的概率模型，不能不加额外物理假设地当作实际光子探测数。

## 33.1　独立 Bernoulli 谱计数

沿用第二十九至三十二章的归一化区间 $[-1,1]$ 与带宽参数 $c=TW>0$。定义
$$
 (K_cf)(x)=\int_{-1}^1
        \frac{\sin(c(x-y))}{\pi(x-y)} f(y)dy
$$
（对 $x=y$ 按 $c/\pi$ 连续延拓）。由定理29.1，它是正、单射、迹类、自伴算子，全部特征值 $0<\lambda_j(c)<1$，计重数列出，满足
$$
 S_c=\sum_j\lambda_j(c)=2c/\pi,\qquad
 D_c=\sum_j\lambda_j(c)(1-\lambda_j(c))
            =\pi^{-2}\log(2c)+O(1)\quad(c\to\infty).
 \tag{33.1}
$$
这里第二式的大参数估计来自定理29.2。无须提前确定特征值在各微分分支上的全局顺序；以下求和与乘积皆与编号无关。

在固定 $c$ 时，取独立的 Bernoulli 随机变量 $X_j$（$j\ge0$），满足 $\Pr(X_j=1)=\lambda_j(c)$。定义 $N_c=\sum_{j\ge0}X_j$，暂允许取值无穷。

**命题 33.1（谱计数的有限性与前两阶矩）。**
$$
 N_c<\infty\quad\text{几乎必然},\qquad
 \mathbb EN_c=S_c,\qquad
 \operatorname{Var}(N_c)=D_c.
 \tag{33.2}
$$

**证明。** 部分和单调趋向 $N_c$，由单调收敛 $\mathbb EN_c=\sum_j\lambda_j=S_c<\infty$，故 $N_c$ 几乎必然有限。如果记尾和 $R_m=\sum_{j>m}X_j$，对有限尾部应用独立性得
$\mathbb ER_m^2=\sum_{j>m}\lambda_j(1-\lambda_j)+(\sum_{j>m}\lambda_j)^2$（可通过非负部分尾和平方的单调收敛取极限）。两项均趋零，所以部分和趋 $N_c$ 于 $L^2$，而方差也趋相应的方差和 $D_c$。证毕。

期望 $S_c$ 通常不是整数，却是整数随机变量的均值；谱迹亏损 $D_c$ 此时不仅是代数谱指标，还恰为所构造计数的方差。

## 33.2　Fredholm 乘积与计数的全部分布

对于正迹类紧算子 $K_c$，其 Fredholm 行列式在本文用谱乘积定义：
$$
 \det(I+(z-1)K_c)=\prod_j[1+(z-1)\lambda_j(c)],\qquad z\in\mathbb C.
 \tag{33.3}
$$
由于 $\sum\lambda_j(c)<\infty$，在任意紧 $z$ 集上有 $\sum_j|(z-1)\lambda_j|$ 一致有界，尾部趋零一致；故乘积在紧集上一致收敛（允许在某些点等于零），是整函数。这个定义足以处理本章，不需引入一般非自伴算子的行列式理论。

**定理 33.2（Fredholm 行列式的概率生成函数）。**
$$
 \mathbb E z^{N_c}=\det(I+(z-1)K_c)\qquad(z\in\mathbb C).
 \tag{33.4}
$$
因而 $\Pr(N_c=m)$ 恰为该整函数在 $z=0$ 处的 $z^m$ 系数。特别地，
$$
 \Pr(N_c=0)=\prod_j(1-\lambda_j)>0,\qquad
 \Pr(N_c=0)\le e^{-S_c}.
 \tag{33.5}
$$

**证明。** 对有限计数和 $N_c^{(m)}=\sum_{j=0}^{m}X_j$，独立性给
$\mathbb E z^{N_c^{(m)}}=\prod_{j=0}^m(1-\lambda_j+\lambda_jz)$。
对任意 $R\ge1$，同一公式及单调收敛得
$$
 \mathbb E R^{N_c}
 =\prod_j[1+(R-1)\lambda_j]\le e^{(R-1)S_c}<\infty .
$$
由于 $N_c$ 几乎必然有限，部分计数最终固定。取 $R=\max(1,|z|)$，乘方的绝对值被可积的 $R^{N_c}$ 控制，故可由支配收敛得到 (33.4)；$z=0,N_c=0$ 处约定 $0^0=1$。计数概率的幂级数在任意有限半径内绝对收敛，故系数对应成立。

在 $z=0$，乘积的有限前段均严格正，且尾部 $\lambda_j\to0$（迹类），故当 $\lambda_j\le1/2$ 时 $0\le-\log(1-\lambda_j)\le2\lambda_j$。尾部对数和有限，乘积严格正；另一方面 $\log(1-\lambda_j)\le-\lambda_j$ 给上界 (33.5)。证毕。

行列式给出了一个单一整函数编码的概率分布。不过从 (33.1) 的迹和方差规模，只能获得某些整体概率性质，不能直接恢复例如空计数概率的尖锐大参数渐近。

## 33.3　计数的三、四阶累积量

对实参数 $s$ 定义累积母函数
$$
 \mathcal K_c(s)=\log\mathbb E e^{sN_c}
       =\sum_j\log(1-\lambda_j+\lambda_j e^s).
$$
对每个紧实 $s$ 区间，单项及其固定有限阶导数可由常数乘 $\lambda_j$ 控制：分母 $1-\lambda_j+\lambda_je^s$ 有统一正下界，求导只产生含 $\lambda_j e^s$ 的分子。因此可以逐项求导。

**命题 33.3（前四阶累积量）。** 记 $v_j=\lambda_j(1-\lambda_j)$，有
$$
 \begin{aligned}
 \mathcal K_c'(0)&=S_c,&
 \mathcal K_c''(0)&=D_c,\\
 \mathcal K_c'''(0)&=\sum_j v_j(1-2\lambda_j),&
 \mathcal K_c''''(0)&=\sum_j v_j(1-6v_j).
 \end{aligned}
 \tag{33.6}
$$
特别地，后二者的绝对值均不超过 $D_c$。

**证明。** 对单项 $\ell_\lambda(s)=\log(1-\lambda+\lambda e^s)$，记
$q(s)=\lambda e^s/(1-\lambda+\lambda e^s)$。求导得 $\ell_\lambda'=q$、$q'=q(1-q)$，再求导
$$
 \ell_\lambda'''=q(1-q)(1-2q),\qquad
 \ell_\lambda''''=q(1-q)[1-6q(1-q)] .
$$
当 $s=0$ 有 $q=\lambda$，逐项相加得到 (33.6)。因为 $0\le v_j\le1/4$，因子 $1-2\lambda_j$ 与 $1-6v_j$ 的绝对值均至多一，故绝对和估计给界。证毕。

归一化的标准化三阶累积量（偏度）为 $D_c^{-3/2}\mathcal K_c'''(0)$，第四阶超额峰度为 $D_c^{-2}\mathcal K_c''''(0)$；当 $c$ 大时二者趋零。这只是前几阶矩的量化，单靠这些矩不能证明分布趋于标准正态；下面直接使用特征函数。

## 33.4　谱计数的对数尺度中心极限

**定理 33.4（标准化谱计数的 Gaussian 极限）。** 当 $c\to\infty$，
$$
 \frac{N_c-S_c}{\sqrt{D_c}}
       \ \Longrightarrow\ N(0,1).
 \tag{33.7}
$$
因此典型的计数涨落尺度是 $\sqrt{D_c}\sim\pi^{-1}\sqrt{\log(2c)}$，不是主计数均值 $S_c$ 的平方根。

**证明。** 记 $Y_j=X_j-\lambda_j$，故中心化、$|Y_j|\le1$、$\mathbb EY_j^2=v_j$、$\mathbb E|Y_j|^3\le v_j$。令 $D=D_c$，由 (33.1) 知 $D\to\infty$。对任意固定实 $t$，Taylor 余项给
$$
 \mathbb E e^{itY_j/\sqrt D}
  =1-\frac{t^2v_j}{2D}+r_{j,c},
  \qquad |r_{j,c}|\le\frac{|t|^3v_j}{6D^{3/2}}.
$$
由于 $v_j\le1/4$，当 $c$ 够大时，各因子与一的差绝对值都小于 $1/2$。可在一附近取解析对数 $\log(1+z)=z+O(|z|^2)$，其余项一致控制。又 $\sum_jv_j=D$、$\sum_jv_j^2\le D/4$，所以
$$
 \sum_j\log\big(\mathbb E e^{itY_j/\sqrt D}\big)
     =-\frac{t^2}{2}
         +O_t(D^{-1/2})+O_t(D^{-1}).
$$
各对数和绝对收敛，且有限部分特征函数的乘积趋于全体计数的中心化特征函数（由第33.1节的均方收敛或支配收敛）。故将上式取指数得到特征函数逐点趋 $e^{-t^2/2}$。由 Lévy 特征函数连续性定理，得到 (33.7)。证毕。

例如对任意固定 $a<b$，分布收敛与 Gaussian 分布连续性给
$$
 \Pr\{S_c+a\sqrt{D_c}\le N_c\le S_c+b\sqrt{D_c}\}
   \longrightarrow \Phi(b)-\Phi(a),
$$
其中 $\Phi$ 为标准正态分布函数。捕获单个整数的概率还需要更强的局部中心极限；下一章将证明该结果，并进一步说明比 $\sqrt D$ 更大的涨落尺度何时仍保留 Gaussian 型指数率。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 对一个仅有三个正特征值 $1/2,1/3,1/4$ 的有限秩正收缩算子，写出 (33.3) 中的生成多项式，求计数为零与三的概率以及均值、方差。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对无限 Bernoulli 谱计数证明，删去第 $m$ 项以后的所有试验造成的计数均方误差恰为 $\sum_{j>m}v_j+(\sum_{j>m}\lambda_j)^2$，并说明该值趋零。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 对单个成功概率为 $1/4$ 的 Bernoulli 变量，从 $\log(3/4+e^s/4)$ 计算前三阶、第四阶累积量，与 (33.6) 的单项形式核对。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 利用 (33.1)、(33.6) 给标准化三阶、四阶累积量关于 $c$ 的衰减阶，解释为什么这两阶趋零自身不等于证明中心极限定理。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 使用 (33.7) 写出事件 $|N_c-S_c|\le2\sqrt{D_c}$ 的极限概率。再由 Chebyshev 不等式给出对所有正 $c$ 的非渐近下界，两者有何区别？

</div>
