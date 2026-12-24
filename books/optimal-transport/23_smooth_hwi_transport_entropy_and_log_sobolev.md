# 第二十三章　由自由能的斜率控制偏离平衡的距离

当自由能沿输运测地线有统一的曲率下界时，它从当前分布走向平衡的下降速度已能提供全局信息。这个速度是对数密度比的梯度与粒子位移的内积，于是熵、输运距离和 Fisher 信息便进入同一个不等式。这里最重要的是把普通的空间梯度转换为分布移动时的斜率，并区分沿途凸性和端点相对熵的界。以下在可直接换元和分部积分的正则类中建立这条连接。

## 23.1 平衡密度与相对熵

设 $Vin C^2(\mathbb R^d)$，且
$$
 0<\kappa I\le D^2V\le KI .
$$
其正二次下界保证 $Z=\int e^{-V(x)}\,dx$ 有限，平衡密度 $\gamma(x)=Z^{-1}e^{-V(x)}$ 为严格正的概率密度，有有限二阶矩和绝对可积的熵。记 $W(\rho,\sigma)=W_2(\rho\,dx,\sigma\,dx)$。相对熵与相对 Fisher 信息定义为
$$
 H(\rho\mid\gamma)=\int\rho\log\frac{\rho}{\gamma}\,dx
     =\mathcal F(\rho)+\log Z,
 \qquad
 I(\rho\mid\gamma)=\int\rho\left\|\nabla\log\frac{\rho}{\gamma}\right\|^2dx .
 \tag{23.1}
$$
这里 $\mathcal F$ 是第二十二章的自由能。在前章的密度正则性之上，另要求出发密度的 Fisher 信息有限。相对熵非负，并且恰在 $\rho=\gamma$ 几乎处处时为零：令 $r=\rho/\gamma$，将非负的 $r\log r-r+1$ 对 $\gamma\,dx$ 积分即得。

## 23.2 速度场怎样进入熵的导数

**定理 23.1（熵的切向下界）。** 取第二十二章条件下的正则最优映射 $T=\nabla\phi$，令 $v=T-\operatorname{id}$，并设 $\rho_t$ 为它给出的位移插值密度。若 $I(\rho_0\mid\gamma)$ 有限，则
$$
 \left.\frac d{dt}\right|_{t=0}H(\rho_t\mid\gamma)
 =\int\rho_0\nabla\log\frac{\rho_0}{\gamma}\cdot v\,dx .
 \tag{23.2}
$$
进而
$$
 H(\rho_1\mid\gamma)\ge H(\rho_0\mid\gamma)+
    \int\rho_0\nabla\log\frac{\rho_0}{\gamma}\cdot v\,dx
    +\frac\kappa2 W(\rho_0,\rho_1)^2 .
 \tag{23.3}
$$

**证明。** 由 (22.3) 的行列式公式及势能换元，右导数首先等于
$$
 \int\rho_0(-\operatorname{div}v+\nabla V\cdot v)\,dx .
$$
$v$ 与 $\nabla V$ 至多线性增长，$\operatorname{div}v$ 有界。为了把散度移到密度上，取光滑截断 $\chi_R$，在 $\|x\|\le R$ 时为一，在 $\|x\|\ge 2R$ 时为零，$0\le\chi_R\le1$ 且 $\|\nabla\chi_R\|\le C_0/R$。由 Fisher 信息有限及二阶矩有限，Cauchy–Schwarz 不等式保证 $\int\rho_0|\nabla\log(\rho_0/\gamma)\cdot v|<\infty$。结合势能项的增长条件，$\int|\nabla\rho_0\cdot v|<\infty$。截断分部积分的误差为 $\int\rho_0 v\cdot\nabla\chi_R$，其绝对值至多为一个常数乘 $\int_{R<\|x\|<2R}\rho_0$，趋于零。令 $R\to\infty$，便得到
$$
 -\int\rho_0\operatorname{div}v=\int\nabla\rho_0\cdot v .
$$
把 $\nabla\log\gamma=-\nabla V$ 代入，即为 (23.2)。对 (22.5) 加上常数 $\log Z$，减去 $H(\rho_0\mid\gamma)$，除以 $t>0$ 后令 $t\downarrow0$，即得 (23.3)。

## 23.3 一个三项不等式与两个端点推论

**定理 23.2（正则类的 HWI、对数 Sobolev 与输运熵界）。** 设 $\rho$ 满足上述密度和 Fisher 条件，且存在满足 (22.1) 的正则凸梯度映射把 $\rho\,dx$ 推向 $\gamma\,dx$。则
$$
 H(\rho\mid\gamma)\le W(\rho,\gamma)\sqrt{I(\rho\mid\gamma)}
           -\frac\kappa2 W(\rho,\gamma)^2 .
 \tag{23.4}
$$
并且
$$
 H(\rho\mid\gamma)\le\frac{I(\rho\mid\gamma)}{2\kappa},
 \qquad
 \frac\kappa2 W(\rho,\gamma)^2\le H(\rho\mid\gamma) .
 \tag{23.5}
$$

**证明。** 取 $\rho_0=\rho,\rho_1=\gamma$。此时终点熵为零；由 (22.2) 和 Cauchy–Schwarz，(23.3) 的内积项至少为 $-\sqrt{I}\,W$。移项即得 (23.4)。写 $w=W$、$q=\sqrt I$，配方
$$
 wq-\frac\kappa2 w^2
    =\frac{q^2}{2\kappa}-\frac\kappa2\left(w-\frac q\kappa\right)^2
$$
给出 (23.5) 左式。要得右式，从平衡密度出发，取原映射的逆。逆映射是凸共轭 $\phi^*$ 的梯度，其导数就是正定 Hessian 的逆，因此仍有统一的正上下界。由于 $\nabla\log(\gamma/\gamma)=0$，出发时熵和导数都为零，(23.3) 立即给出右式。

以上证明只覆盖明示的正则映射类，并不从任意正密度自动推出全局 Hessian 上下界。更一般的测度论框架与结论见 Otto 和 Villani 的 [Generalization of an Inequality by Talagrand and Links with the Logarithmic Sobolev Inequality](https://www.sciencedirect.com/science/article/pii/S0022123699935577)。

**例 23.3。** 对 $V(x)=\kappa\|x\|^2/2$，若 $\rho$ 是把 $\gamma$ 平移 $b$ 所得的高斯密度，则 $\nabla\log(\rho/\gamma)=\kappa b$，其相对熵为 $\kappa\|b\|^2/2$。由于平移是最优配对，$W=\|b\|$，且 $I=\kappa^2\|b\|^2$。全部三条界同时取等，说明这些系数在正则类中已不能统一改善。

## 23.4 习题

<div data-mb-exercise="ch23-ex01">

**23.1** 直接由两份等协方差的高斯密度计算例 23.3 的相对熵、Fisher 信息及最优代价，验证 (23.4)–(23.5) 的全部等号。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2** 在一维取 $\gamma=N(0,1)$、$\rho=N(0,s^2)$，$s>0$。求 $H,I,W$ 的显式表达式；在 $s=2$ 时比较三条界。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3** 直接从标量不等式证明相对熵的非负性和零熵刻画。若 $\rho$ 的总质量不要求为一，为什么同一结论未必成立？给出反例。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4** 取严格正的 $C^1$ 函数 $f$，满足 $\int f^2\gamma=1$，且 $\rho=f^2\gamma$ 属于定理 23.2 的正则类。把 (23.5) 左式推成函数形式的对数 Sobolev 不等式。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5** 对一般满足本章 Hessian 条件的势能 $V$，取 $\rho(x)=\gamma(x-b)$。计算其输运距离，并证明 $H(\rho\mid\gamma)\ge\kappa\|b\|^2/2$。要求既用输运熵界，又直接用势能的 Taylor 积分余项各证明一次。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
