# 第三十七章　凸函数与尺度变量如何共同保持凸性：闭透视函数及零尺度的后退边界

第三十五章用后退函数描述闭凸函数在无穷远处的一阶几何，第三十六章通过上图集的和研究下确界卷积的闭性。本章研究另一种将凸函数变成几何对象的操作：给函数的自变量和值同时加入尺度变量。这种透视操作在正尺度上具有熟悉的公式，却在尺度趋于零时出现必须认真处理的边界。我们将证明正确的闭扩张由后退函数唯一给出，并将其识别为原上图集的锥化闭包及一个凸集的支撑函数。

## 37.1　正尺度上的透视函数

设 $f:\mathbb R^n\to(-\infty,+\infty]$ 为真下半连续凸函数，记有效域 $\operatorname{dom} f$ 非空且函数从不取 $-\infty$。在扩展空间 $\mathbb R^n\times\mathbb R$ 中，先定义正尺度透视

$$
 P_+(x,t)=
 \begin{cases}
 t f(x/t),&t>0,\\
 +\infty,&t\le0 .
 \end{cases}
 \tag{37.1}
$$

这里 $t>0$ 时约定 $t\cdot(+\infty)=+\infty$，因此不存在零乘无穷的歧义。$P_+$ 为真凸函数。确实对两个有限值点 $(x_i,t_i)$、$i=1,2$，有 $t_i>0$。取 $0\le\lambda\le1$，令 $t=\lambda t_1+(1-\lambda)t_2>0$。则

$$
 \frac{\lambda x_1+(1-\lambda)x_2}{t}
  =\frac{\lambda t_1}{t}\frac{x_1}{t_1}
      +\frac{(1-\lambda)t_2}{t}\frac{x_2}{t_2}.
$$

右边是两个原自变量的凸组合。用 $f$ 凸性并乘 $t$，得到

$$
 P_+(\lambda x_1+(1-\lambda)x_2,t)
 \le\lambda P_+(x_1,t_1)+(1-\lambda)P_+(x_2,t_2).
$$

只需对有限值点检验凸性，因为具有正权的无穷项使相应上界平凡成立。真性来自任取 $z_0\in\operatorname{dom}f$、$t=1$。此外对任意 $s>0$，$P_+(sx,st)=sP_+(x,t)$。

然而 $P_+$ 一般不是下半连续函数：取 $x=t z_0$、$t\downarrow0$，则 $P_+(x,t)=tf(z_0)\to0$，而 $P_+(0,0)=+\infty$。更一般的非零 $x$ 在零尺度处也可能有有限的闭扩张值。因为 $x/t$ 可能逃向无穷远，这正是后退函数需要发挥作用的地方。

## 37.2　闭透视的公式及支撑函数表示

回顾凸共轭 $f^*(p)=\sup_z[p\cdot z-f(z)]$；由真闭凸性，$f^*$ 也是真闭凸函数且 $f=f^{**}$。定义闭透视

$$
 P_f(x,t)=
 \begin{cases}
 t f(x/t),&t>0,\\
 f^\infty(x),&t=0,\\
 +\infty,&t<0,
 \end{cases}
 \tag{37.2}
$$

其中 $f^\infty$ 是第三十五章的后退函数。为了证明这确实是所要求的闭凸扩张，考虑闭凸集

$$
 C_f=\{(p,r)\in\mathbb R^n\times\mathbb R:
                           f^*(p)+r\le0\}.
 \tag{37.3}
$$

它是 $f^*$ 上图集沿最后一个坐标反射的像，所以闭凸且非空；也可直接由 $f^*$ 的下半连续凸性得出。因为 $r$ 有实值，属于 $C_f$ 必要求 $f^*(p)<+\infty$。

**定理 37.1（闭透视的支撑表示）。** 对任意 $(x,t)\in\mathbb R^{n+1}$，

$$
 P_f(x,t)=\sigma_{C_f}(x,t)
       :=\sup_{(p,r)\in C_f}(p\cdot x+rt).
 \tag{37.4}
$$

因而 $P_f$ 是真下半连续凸函数、正齐次，并满足 $P_f(0,0)=0$。

**证明。** 若 $t>0$，固定 $p\in\operatorname{dom}f^*$ 后，最大允许 $r=-f^*(p)$ 给最高值。因此

$$
 \begin{aligned}
 \sigma_{C_f}(x,t)
 &=\sup_{p\in\operatorname{dom}f^*}(p\cdot x-t f^*(p))\\
 &=t f^{**}(x/t)=t f(x/t).
 \end{aligned}
$$

若 $t=0$，变量 $r$ 不影响目标，而且每个 $p\in\operatorname{dom}f^*$ 都存在允许的 $r$，所以由定理35.4，

$$
 \sigma_{C_f}(x,0)=\sup_{p\in\operatorname{dom}f^*}p\cdot x
                        =f^\infty(x).
$$

若 $t<0$，任选一个有效 $p$，令 $r\to-\infty$ 仍满足 (37.3)，使 $p\cdot x+rt\to+\infty$。这刚好匹配 (37.2) 的全部情况。由于支撑函数是线性函数族的上确界，凸且下半连续；非空的 $C_f$ 保证不会取 $-\infty$，在原点值为零，并且正齐次。证毕。

从此式可见零尺度边界有很明确的意义：它只依赖 $f^*$ 有效域中允许的斜率，而与每一个斜率对应的常数代价 $f^*(p)$ 无关。这与无穷远几何在齐次主项上不再依赖基点相一致。

## 37.3　为什么这是正尺度透视的闭包，而非任意下半连续扩张

**定理 37.2（闭透视的上图锥化）。** 采用坐标顺序 $(x,t,\eta)$，则

$$
 \operatorname{epi}P_f
   =\overline{\{(t z,t,t u):t>0,\ (z,u)\in\operatorname{epi}f\}} .
 \tag{37.5}
$$

因此 $P_f$ 恰是正尺度透视 (37.1) 的下半连续闭扩张。

**证明。** 集合右侧闭包前的部分恰为 $\operatorname{epi}P_f$ 中 $t>0$ 部分。由于定理37.1 给该上图集闭性，其闭包必包含于 $\operatorname{epi}P_f$。反向包含只需要考虑有限上图点 $(d,0,r)$，其中 $r\ge f^\infty(d)$。取固定 $z_0\in\operatorname{dom}f$。由后退函数的定义和定理35.3，

$$
 f(z_0+s d)\le f(z_0)+s r,\qquad s\ge0 .
$$

故对 $s>0$，原上图中点 $(z_0+s d,f(z_0)+sr)$ 乘尺度 $t=1/s$ 给

$$
 (d+z_0/s,\ 1/s,\ r+f(z_0)/s).
$$

这些点属于右侧闭包前的集合，并在 $s\to\infty$ 时趋于 $(d,0,r)$。由于 $P_f$ 在负尺度取 $+\infty$，那一侧没有需要处理的有限上图点。于是两集合相等。证毕。

注意这里的逼近路径不是无条件地固定 $x=d$ 后让 $t\downarrow0$；原函数有效域可能是平移的低维集合，使固定 $d/t$ 永远不在有效域内。正确的上图闭包允许 $x=d+tz_0$ 同时变化。比如取 $f=\iota_{\{(x_1,x_2):x_2=1\}}$，其后退方向为 $d_2=0$ 的水平线，固定非零水平向量 $d$ 时 $d/t$ 的第二坐标始终为零，故正尺度值为无穷；但 $(d_1,t)$ 的原坐标在除以 $t$ 后第二坐标为一，确实给出趋于水平零尺度向量的零代价路径。

## 37.4　范数、平方范数和指示函数的例子

若 $f(z)=\|z\|$ 为任意范数，则 $f$ 正齐次且 $f^\infty(x)=\|x\|$，可由三角不等式把割线斜率夹在趋于相同值的上下界中。因此

$$
 P_f(x,t)=
 \begin{cases}\|x\|,&t\ge0,\\+\infty,&t<0.\end{cases}
 \tag{37.6}
$$

此时正尺度没有改变量值，零尺度边界可以包含任意 $x$。另一方面若 $f(z)=\|z\|_2^2/2$，则对 $d\ne0$，

$$
 \frac{f(z+sd)-f(z)}s=z\cdot d+\frac{s}{2}\|d\|_2^2
                                \longrightarrow+\infty.
$$

故 $f^\infty(0)=0$ 且在非零方向取 $+\infty$，从而

$$
 P_f(x,t)=
 \begin{cases}
 \|x\|_2^2/(2t),&t>0,\\
 0,&x=0,\ t=0,\\
 +\infty,&\text{其他情形}.
 \end{cases}
 \tag{37.7}
$$

这是经典二次除尺度函数，其上图可以写为闭凸锥

$$
 \{(x,t,\eta): t\ge0,\ \eta\ge0,\ 2t\eta\ge\|x\|_2^2\}.
 \tag{37.8}
$$

当 $t=0$ 时最后的约束本身强制 $x=0$，所以该锥自动编码正确的零尺度边界。

再如对非空闭凸集 $D$，取 $f=\iota_D$（集合上为零、外部为 $+\infty$）。由后退函数定义，$f^\infty=\iota_{\operatorname{rec}D}$：如果 $d$ 是后退方向，整个射线都在 $D$，割线值恒零；否则某处射线离开 $D$，后退函数为无穷。于是

$$
 P_f(x,t)=0
 \quad\Longleftrightarrow\quad
 \begin{cases}
 x\in tD,&t>0,\\
 x\in\operatorname{rec}D,&t=0,
 \end{cases}
$$

其他情形为 $+\infty$。特别原集合有界时零尺度只允许 $x=0$，无界时则沿其所有后退方向扩张，这与定理37.2 的锥化几何一致。

**小结。** 正尺度透视把自变量和值一起缩放，从而保持凸性，但是闭性需要在零尺度处补上精确的后退函数边界。支撑表示给统一的凸性证明，上图锥化证明给闭包的实际逼近路径，而范数、二次函数和集合指示的例子展现了三种不同的边界行为。

## 习题

<div data-mb-exercise="ch37-ex01">

取 $f(z)=az+b$，其中 $a,b\in\mathbb R$，求 $f^\infty$、$P_f$ 和 $C_f$。

</div>

<div data-mb-exercise="ch37-ex02">

取 $f(z)=|z|+2$，求 $P_f$ 的所有尺度分支，并说明零尺度处为何没有常数二的贡献。

</div>

<div data-mb-exercise="ch37-ex03">

令 $D=[1,\infty)\subset\mathbb R$，$f=\iota_D$。证明 $P_f=\iota_{\{(x,t):x\ge t\ge0\}}$。

</div>

<div data-mb-exercise="ch37-ex04">

取 $f(z)=(z-1)^2/2$，求 $P_f(0,0)$、$P_f(1,0)$，并给在正尺度趋于 $(0,0)$ 的一条使透视值恒零的路径。

</div>

<div data-mb-exercise="ch37-ex05">

对 $f(z)=\|z\|_2^2/2$，由 (37.3) 求 $C_f$；再固定 $(x,t)$ 且 $t>0$，直接最大化 (37.4) 以核对二次透视公式。

</div>
