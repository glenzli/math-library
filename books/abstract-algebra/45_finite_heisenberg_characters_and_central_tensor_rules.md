# 第四十五章　有限 Heisenberg 群：中心怎样唯一指定一个高维表示

有限 Heisenberg 群的典型特征是中心记录平移与相位乘法的交换关系。本章利用正规阿贝尔子群上的线性特征标及其共轭轨道，分类不可约复表示，构造函数空间上的具体模型，并确定不同中心特征标对应表示的张量积分解。

## 45.1 三个坐标的乘法与中心

固定素数 $p$，对 $x,y,z\in\mathbb F_p$，将 $(x,y,z)$ 识别为三阶上三角幺幂矩阵 $\begin{pmatrix}1&x&z\\0&1&y\\0&0&1\end{pmatrix}$。由矩阵乘法，群乘法为

$$
 (x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').
$$

记该 $p^3$ 阶群为 $H_p$。由乘法公式，两个元素 $(x,y,z)$ 与 $(x',y',z')$ 交换当且仅当 $xy'-x'y=0$；分别选取 $(x',y')=(0,1),(1,0)$ 可知中心恰为 $Z=\{(0,0,z):z\in\mathbb F_p\}$。按照交换子约定 $ghg^{-1}h^{-1}$，直接由乘法得交换子为 $(0,0,xy'-x'y)$，其第三坐标可取遍 $\mathbb F_p$（例如令 $x=1,y=x'=0$ 而任取 $y'$），因此交换子群也是 $Z$。第一、二坐标的投影为到加法群 $\mathbb F_p^2$ 的满同态，核为 $Z$，故阿贝尔化同构于该加法群。因此全部一维复特征标恰为

$$
 \eta_{a,b}(x,y,z)=\zeta^{a x+b y},\qquad
 \zeta=e^{2\pi\mathrm i/p},\quad a,b\in\mathbb F_p.
$$

指数均按模 $p$ 理解。正规阿贝尔子群 $A=\{(0,y,z)\}$ 是第一坐标同态的核，其特征标写为 $\lambda_{b,c}(0,y,z)=\zeta^{by+cz}$。

## 45.2 非平凡中心特征标的一条轨道

**定理（有限 Heisenberg 群的不可约表示）。** 除上述 $p^2$ 个一维表示外，每个非零 $c\in\mathbb F_p$ 唯一确定一个 $p$ 维不可约表示 $\rho_c$，其中心元素作用为标量 $\zeta^{cz}$。对应的特征标为

$$
 \chi_c(x,y,z)=
 \begin{cases}
 p\zeta^{cz},&x=y=0,\\
 0,&(x,y)\ne(0,0).
 \end{cases}
$$

**证明。** 令 $g_t=(t,0,0)$（$t\in\mathbb F_p$），这族元素为 $H_p/A$ 的左陪集代表。由乘法公式 $g_t^{-1}(0,y,z)g_t=(0,y,z-ty)$，所以 $\lambda_{b,c}$ 在相应共轭作用下变为 $\lambda_{b-ct,c}$。由于 $A$ 阿贝尔，$A$ 的共轭作用不改变其线性特征标。若 $c\ne0$，映射 $t\mapsto b-ct$ 为双射，故这些代表给出全部 $p$ 个互异类型，惯性群恰为 $A$。由惯性群对应，$\operatorname{Ind}_A^{H_p}\lambda_{b,c}$ 为次数 $[H_p:A]=p$ 的不可约表示；改变 $b$ 只改变同一轨道的代表元，故不改变诱导表示的同构类型。

因 $A$ 正规，诱导特征标在 $A$ 外为零。在 $A$ 上，诱导公式给出 $\sum_{t\in\mathbb F_p}\zeta^{(b-ct)y+cz}$，当 $y\ne0$ 时是非平凡单位根的完整几何级数之和，等于零；当 $y=0$ 时为 $p\zeta^{cz}$。不同的 $c$ 在中心上即可区分。最后所得不可约表示的次数平方和为 $p^2+(p-1)p^2=p^3$，故已穷尽全部不可约表示。

## 45.3 把诱导表示直接写成一个函数空间

在全体函数 $f:\mathbb F_p\to\mathbb C$ 构成的复向量空间上定义

$$
 (\rho_c(x,y,z)f)(t)=\zeta^{c(z+yt)}f(t+x).
$$

**命题（位置与相位的模型）。** 对 $c\ne0$，该公式给出上一节的 $\rho_c$。

**证明。** 对任意函数 $f$ 及 $t\in\mathbb F_p$，算子复合 $(\rho_c(x,y,z)\rho_c(x',y',z')f)(t)$ 为 $\zeta^{c(z+z'+xy'+(y+y')t)}f(t+x+x')$，与群乘法中的 $(x+x',y+y',z+z'+xy')$ 相符。单位元作用为恒等，因此给出群表示。若 $x\ne0$，在单点示性函数基中，该算子置换基线且没有固定基线（同时乘相位），故矩阵无非零对角项，迹为零。若 $x=0$，矩阵为对角阵，迹为 $\sum_{t\in\mathbb F_p}\zeta^{c(z+yt)}$。当 $y=0$ 时值为 $p\zeta^{cz}$，当 $y\ne0$ 时因 $c\ne0$，等比级数之和为0。故特征标与上一节的 $\chi_c$ 相同，由有限群复表示的特征标唯一性知两者同构。

此函数空间模型给出平移与相位乘法之间的关系。若记 $T_x=\rho_c(x,0,0)$、$M_y=\rho_c(0,y,0)$，则 $T_xM_y=\zeta^{cxy}M_yT_x$。交换两个算子的次序时所得标量因子来自群的中心。

## 45.4 中心特征标相加，张量分解随之改变

**定理（张量规则）。** 若 $c,d\ne0$，则

$$
 \rho_c\otimes\rho_d\simeq
 \begin{cases}
 \rho_{c+d}^{\oplus p},&c+d\ne0,\\
 \displaystyle\bigoplus_{a,b\in\mathbb F_p}\eta_{a,b},&c+d=0.
 \end{cases}
$$

另有 $\rho_c\otimes\eta_{a,b}\simeq\rho_c$。

**证明。** 张量积的特征标为两个特征标的逐点乘积。$\chi_c\chi_d$ 在中心外为零，在中心元素 $(0,0,z)$ 上为 $p^2\zeta^{(c+d)z}$。若 $c+d\ne0$，所得恰为 $p\chi_{c+d}$，故张量积分解为 $p$ 个同构的 $\rho_{c+d}$。若 $c+d=0$，中心上恒取 $p^2$。另一方面，$\sum_{a,b\in\mathbb F_p}\eta_{a,b}(x,y,z)=(\sum_{a\in\mathbb F_p}\zeta^{ax})(\sum_{b\in\mathbb F_p}\zeta^{by})$，当 $x=y=0$ 时值为 $p^2$，当 $(x,y)\ne(0,0)$ 时至少一个因子为0；于是两特征标相等，得到所列一维分解。最后每个 $\eta_{a,b}$ 在中心上取1，且 $\chi_c$ 在中心外为零，故 $\chi_c\eta_{a,b}=\chi_c$，即张量扭转不改变同构类型。

## 习题

<div data-mb-exercise="ch45-ex01">

写出 $(x,y,z)$ 的逆元，计算其与 $(x',y',z')$ 的交换子。用结果证明中心与交换子群相等。

</div>

<div data-mb-exercise="ch45-ex02">

取 $p=3,c=1$。列出 $\lambda_{0,1}$ 在三个陪集代表下的轨道，并计算对应表示在 $(0,1,2)$ 与 $(0,0,2)$ 上的特征标值。

</div>

<div data-mb-exercise="ch45-ex03">

在函数空间模型中用 $T_x,M_y$ 验证交换关系中的标量因子，并独立于诱导理论证明该模型在 $c\ne0$ 时不可约。

</div>

<div data-mb-exercise="ch45-ex04">

若 $p=5$，分别分解 $\rho_1\otimes\rho_2$、$\rho_1\otimes\rho_4$，核对维数，并确定 $\rho_1^\vee$ 的同构类型。

</div>

<div data-mb-exercise="ch45-ex05">

若 $p=2$，写出群的不可约表示的次数及重数分布，计算唯一二维表示的张量平方，并构造一个四阶元素，从而说明 $H_2$ 中并非每个元素的平方都是一。

</div>

[查看本章题解](SOLUTIONS.md#第四十五章)
