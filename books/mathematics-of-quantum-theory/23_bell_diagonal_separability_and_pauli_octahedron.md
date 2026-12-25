# 第二十三章　三组配对相关值，怎样围出一只可分态的八面体

上一章的部分转置判据对纯态恰好用得上，但混态通常不该仅凭一个正矩阵就宣布可分。若将范围缩到一类有共同本征基的两位态，情况可以完全说明：直接计算给出一个八面体作为必要区域，而该区域每个顶点都有明确的乘积混合制法，所以在这个家族里必要条件也成了充分条件。除了画出区域，本章还把测得的一个负本征值对应到占比最高的 Bell 态，区分仅有强相关和已经不能用可分混合解释。

## 23.1　表中四种符号先给出状态本身的正性

任取两位态的以下子族，
$$
     \rho(t)=\tfrac14[I\otimes I+
             t_x X\otimes X+t_y Y\otimes Y+t_z Z\otimes Z],
          \quad t\in\mathbb R^3 ,
 \tag{23.1}
$$
其中 $X,Y,Z$ 是 Pauli 矩阵，取 $Y|0\rangle=i|1\rangle$、$Y|1\rangle=-i|0\rangle$。三个张量两两交换，在
$\Phi^\pm=(|00\rangle\pm|11\rangle)/\sqrt2$、$\Psi^\pm=(|01\rangle\pm|10\rangle)/\sqrt2$ 上共同对角。对 $X\otimes X,Y\otimes Y,Z\otimes Z$，各符号如下：

| Bell 向量 | $X\otimes X$ | $Y\otimes Y$ | $Z\otimes Z$ |
| --- | --- | --- | --- |
| $\Phi^+$ | $+$ | $-$ | $+$ |
| $\Phi^-$ | $-$ | $+$ | $+$ |
| $\Psi^+$ | $+$ | $+$ | $-$ |
| $\Psi^-$ | $-$ | $-$ | $-$ |

例如 $\Phi^+$ 的两个项在 $X\otimes X$ 下互换，在 $Z\otimes Z$ 下各有正号，$Y\otimes Y$ 则互换且加负号；其余类似，也可用 $(X\otimes X)(Z\otimes Z)=-Y\otimes Y$ 校对。四个符号向量 $s$ 的乘积都是负一。状态本身的本征值是 $p_s=(1+s\cdot t)/4$；必须四个都非负才是合法状态。这样的状态正好可用四个 Bell 向量的概率混合表示。

## 23.2　转置多出的四条平面恰好切出可分区域

按[第二十二章](22_partial_transpose_and_pure_state_negativity.md)对第二因子转置。因为 $X^{\mathsf T}=X$、$Z^{\mathsf T}=Z$、$Y^{\mathsf T}=-Y$，它将 $t_y$ 换号。因此部分转置本征值对应符号乘积为正的另外四组；合法状态若还要部分转置正，就必须满足全部八组 $1+s\cdot t\ge0$。这等价于
$$
            |t_x|+|t_y|+|t_z|\le1 .
 \tag{23.2}
$$
右边已同时保证状态本身和部分转置的正性。这个区域是三维八面体，不是三根轴各自的模长约束。

**定理 23.1（Bell 对角家族中的可分性）。** 对 (23.1) 的合法状态，可分、部分转置正半定、满足 (23.2) 三者等价。

**证明。** 可分必有正的部分转置，前面的八个不等式给必要区域。为证明充分，对任一轴 $\sigma\in\{X,Y,Z\}$ 的本征投影 $P_a=(I+a\sigma)/2$，$a=\pm1$。计算
$$
 \tfrac14(I\otimes I+\varepsilon\,\sigma\otimes\sigma)
       =\tfrac12(P_+\otimes P_{\varepsilon}
                          +P_-\otimes P_{-\varepsilon}),
                \qquad \varepsilon=\pm1.
 \tag{23.3}
$$
所以八面体六个顶点的状态皆可分。若 $\sum_i |t_i|\le1$，以 $|t_i|$ 权重取各自带符号的顶点，再给原点状态 $I/4$ 权重 $1-\sum_i|t_i|$；线性表示 (23.1) 正给这组混合。原点是两个局部最大混态的乘积，故整个混合可分。$\square$

另一个等价读数是最大 Bell 概率。部分转置的四个符号向量恰为原四个的相反数，所以其谱为 $1/2-p_s$。在合法概率下，至多一个 $p_s>1/2$，因此
$$
      \mathcal N(\rho(t))=\max(0,\max_s p_s-1/2).
 \tag{23.4}
$$
例如将 Bell 向量 $\Psi^-$ 对应的纯态 以权 $a\in[0,1]$ 与 $I/4$ 混合，$t=(-a,-a,-a)$，可分门槛是 $a\le1/3$。这个精确分界来自已经指定的矩阵家族，而不是对所有两体混态的任意近似替代。

## 习题

<div data-mb-exercise="ch23-ex01">

**23.1　用一个 Bell 向量核对符号。** 直接作用 $X\otimes X,Y\otimes Y,Z\otimes Z$ 于 $\Psi^+$，从位元交换算出该行三组符号。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2　各轴同样反相关的门槛。** 对 $\rho=a|\Psi^-\rangle\langle\Psi^-|+(1-a)I/4$，求最大 Bell 概率与 $\mathcal N$，并给 $a=1/3$ 的显式可分混合。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3　一份有三组相关但仍可分的配方。** 给 $t=(1/5,-3/10,2/5)$，写出它用三个轴顶点状态与原点混合的权。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4　有一个主成分占六成。** 给 Bell 概率 $(3/5,1/5,1/10,1/10)$，求部分转置的四个本征值和 $\mathcal N$。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5　只知道两轴，何时足以否定可分。** 在此 Bell 对角家族中给定 $t_x,t_z$。求存在可分的 $t_y$ 补全的充要条件；若可补全，是否能据此宣布真实状态可分？给出一组相同两轴读数对应的两种情形。

</div>

[查看本章题解](SOLUTIONS.md#第二十三章)
