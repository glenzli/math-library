# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1**

由定义 1.1，$S$ 固定 $E_{11}$，互换 $E_{12}$ 与 $E_{21}$，不对系数取共轭。因此
$$
S\psi=\frac{E_{11}+2E_{21}+\mathrm i E_{12}}{\sqrt6}.
$$
按命题 1.4 取半和、半差，再用命题 1.5 的 $s_{12},a_{12}$ 表示，得
$$
P_+\psi=\frac1{\sqrt6}\left(E_{11}+
\frac{2+\mathrm i}{\sqrt2}s_{12}\right),\qquad
P_-\psi=\frac{2-\mathrm i}{\sqrt{12}}a_{12}.
$$
命题 1.5 保证 $E_{11}$ 与 $s_{12}$ 是相互正交的单位向量，$a_{12}$ 也是单位向量。又因 $|2+\mathrm i|^2=|2-\mathrm i|^2=5$，所以
$$
\|P_+\psi\|^2=\frac{1+5/2}{6}=\frac7{12},\qquad
\|P_-\psi\|^2=\frac5{12}.
$$
若交换保持射线，则 $S\psi=\lambda\psi$，且命题 1.2 的 $S^2=I$ 迫使 $\lambda=\pm1$。按投影公式，此时必有一个投影为零。这里两个投影都非零，所以交换不保持 $\mathbb C\psi$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2**

记 $\alpha=\langle u,v\rangle_H$。由第 1.1 节的张量积内积公式，两个乘积向量 $u\otimes v$ 与 $v\otimes u$ 都是单位向量，并且
$$
\langle u\otimes v,v\otimes u\rangle_{\mathcal K}
=\langle u,v\rangle_H\langle v,u\rangle_H=|\alpha|^2.
$$
定义 1.1 和命题 1.4 给出 $P_\pm(u\otimes v)=(u\otimes v\pm v\otimes u)/2$。展开范数平方，得到
$$
\|P_\pm(u\otimes v)\|^2
=\frac14(1+1\pm 2|\alpha|^2)
=\frac{1\pm|\alpha|^2}{2}.
$$
由内积的线性约定，$v-\alpha u$ 与 $u$ 正交。因此 $\|v-\alpha u\|^2=1-|\alpha|^2$。反对称投影为零等价于 $|\alpha|^2=1$，也就等价于 $v=\alpha u$。由于 $u,v$ 都非零，这正是它们线性相关的条件。若 $|\alpha|^2<1$，将反对称投影除以其范数，得到
$$
\frac{u\otimes v-v\otimes u}{\sqrt{2(1-|\alpha|^2)}}.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3**

按例题 1.9 的下标，令 $s_{01}=(E_{01}+E_{10})/\sqrt2$、$a_{01}=(E_{01}-E_{10})/\sqrt2$。由命题 1.5，$s_{01}\in\mathcal K_+$，$a_{01}\in\mathcal K_-$。算子 $A$ 只作用于第一因子，所以 $AE_{01}=0$、$AE_{10}=\varepsilon E_{10}$。于是
$$
As_{01}=\frac{\varepsilon}{\sqrt2}E_{10}
=\frac{\varepsilon}{2}(s_{01}-a_{01}).
$$
因为 $\varepsilon>0$，这个向量有非零的反对称分量。由命题 1.4 的直和分解，它不在 $\mathcal K_+$ 中。

对任意 $u,v\in H$，先交换、再作用 $A$、最后交换，得到
$$
SAS(u\otimes v)=S(hv\otimes u)=u\otimes hv.
$$
乘积向量张成 $\mathcal K$，故 $SAS=I_H\otimes h$。于是 $B=(h\otimes I_H+I_H\otimes h)/2$。按命题 1.7，这个算子与 $S$ 对易；因此对 $S\psi=\sigma\psi$ 的向量，有 $SB\psi=BS\psi=\sigma B\psi$，所以 $B$ 保持 $\mathcal K_+$ 和 $\mathcal K_-$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4**

以 $0,1,2$ 为下标，使用命题 1.5 的 $E_{ii},s_{ij},a_{ij}$。按命题 1.7，每个这样的向量的能量都是两个下标对应的单粒子能量之和。两个下标都是 $0$ 时，总能量为 $0$；恰有一个下标为 $0$ 时，总能量为 $\varepsilon$；两个下标都非零时，总能量为 $2\varepsilon$。逐组列出得到：

| 能量 | 对称子空间中的基向量 | 重数 | 反对称子空间中的基向量 | 重数 |
| --- | --- | --- | --- | --- |
| $0$ | $E_{00}$ | $1$ | 无 | $0$ |
| $\varepsilon$ | $s_{01},s_{02}$ | $2$ | $a_{01},a_{02}$ | $2$ |
| $2\varepsilon$ | $E_{11},E_{22},s_{12}$ | $3$ | $a_{12}$ | $1$ |

命题 1.5 保证表中没有漏项。由定义 1.8，
$$
Z_+(\beta)=1+2e^{-\beta\varepsilon}+3e^{-2\beta\varepsilon},
\qquad
Z_-(\beta)=2e^{-\beta\varepsilon}+e^{-2\beta\varepsilon}.
$$
所求的反对称态可取
$$
a_{12}=\frac{e_1\otimes e_2-e_2\otimes e_1}{\sqrt2}.
$$
其中每一项的两个因子都属于能量为 $\varepsilon$ 的单粒子本征空间，但 $e_1$ 与 $e_2$ 是不同的正交方向，所以反对称组合非零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5**

取 $h$ 的一组标准正交本征基。由命题 1.5 和命题 1.7，每个对角项 $E_{ii}$ 只在对称子空间贡献一项 $e^{-2\beta\epsilon_i}$；每个 $i<j$ 则给两个子空间各贡献一项 $e^{-\beta(\epsilon_i+\epsilon_j)}$。定义 1.8 因而给出
$$
\begin{aligned}
Z_+(\beta)&=\sum_{i=1}^d e^{-2\beta\epsilon_i}
+\sum_{i<j} e^{-\beta(\epsilon_i+\epsilon_j)},\\
Z_-(\beta)&=\sum_{i<j}e^{-\beta(\epsilon_i+\epsilon_j)}.
\end{aligned}
$$
展开 $z(\beta)^2$，对角项之和是 $z(2\beta)$；每个 $i<j$ 的项则在有序下标 $(i,j)$ 和 $(j,i)$ 各出现一次。因此
$$
z(\beta)^2=z(2\beta)+2\sum_{i<j}e^{-\beta(\epsilon_i+\epsilon_j)}.
$$
将非对角项之和代回两个配分和，得到所求的 $(z(\beta)^2\pm z(2\beta))/2$。

在 $\beta=0$ 时，$z(0)=d$，所以 $Z_+(0)=d(d+1)/2$、$Z_-(0)=d(d-1)/2$，与命题 1.5 一致。若 $d=0$，所有和都是空和，两个配分和都为零。若 $d=1$，则 $Z_+(\beta)=e^{-2\beta\epsilon_1}$、$Z_-(\beta)=0$：对称空间只有一个能量方向，反对称空间没有可以计数的态。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1**

$E_{112}$ 的轨道是 $\{E_{112},E_{121},E_{211}\}$，每个向量在六个排列中出现两次。由命题 2.2，
$$
\Pi_{3,+}E_{112}=\frac{E_{112}+E_{121}+E_{211}}3,\qquad
\|\Pi_{3,+}E_{112}\|^2=\frac{3}{9}=\frac13.
$$
交换前两个位置不改变 $E_{112}$。在反对称排列平均里，将每个排列与它右乘这个交换所得的排列配对，两项送到同一向量、符号相反。因此 $\Pi_{3,-}E_{112}=0$，范数平方为零。

对 $E_{123}$，三个模式都不同，六个排列给出的项互相正交。按定理 2.4，取递增顺序作为正号参考，归一化的反对称向量为
$$
v=\frac{E_{123}+E_{231}+E_{312}-E_{132}-E_{213}-E_{321}}{\sqrt6}.
$$
分子中的前三项是偶排列，后三项是奇排列。反对称投影把同一个分子除以 $6$，故 $\Pi_{3,-}E_{123}=v/\sqrt6$，范数平方为 $1/6$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2**

设 $k$ 为能量为 $\varepsilon$ 的两个模式的总占据数，则总能量是 $k\varepsilon$，最低模式占据 $3-k$ 次。玻色情形，两个高能模式的占据可取 $(a,k-a)$，$a=0,\ldots,k$，每个给出一个独立的占据数态。费米情形，因为粒子总数为 $3$，三个模式必须各占一次，故仅有 $k=2$ 那一项。由此得到：

| 总能量 | 玻色重数 | 费米重数 |
| --- | --- | --- |
| $0$ | $1$ | $0$ |
| $\varepsilon$ | $2$ | $0$ |
| $2\varepsilon$ | $3$ | $1$ |
| $3\varepsilon$ | $4$ | $0$ |

取 $q=e^{-\beta\varepsilon}$，按能量加权即
$$
Z_3^+=1+2q+3q^2+4q^3,\qquad Z_3^-=q^2.
$$
费米限制为同一个模式至多一颗。两个能量均为 $\varepsilon$ 的正交模式是两个方向，所以可分别占据；全占据的反对称向量由定理 2.4 的非零带符号和给出。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3**

记 $\eta=\eta_\sigma$，并省略固定的 $\beta$。由递推，$Z_0^\sigma=1$、$Z_1^\sigma=p_1$、$2Z_2^\sigma=p_1^2+\eta p_2$，故
$$
3Z_3^\sigma=p_1Z_2^\sigma+\eta p_2 Z_1^\sigma+\eta^2 p_3
=\frac{p_1^3+3\eta p_1p_2+2p_3}{2}.
$$
于是 $Z_3^\sigma=(p_1^3+3\eta p_1p_2+2p_3)/6$。在 $\beta=0$ 时每个 $w_j=1$，所有 $p_\ell=d$，所以上式化为
$$
Z_3^+(0)=\frac{d(d+1)(d+2)}6,\qquad
Z_3^-(0)=\frac{d(d-1)(d-2)}6.
$$
对 $d\ge1$，第一式是选择三个圆点位置的 $\binom{d+2}{3}=\binom{d+2}{d-1}$；第二式是选三个不同模式的 $\binom d3$，在 $d=1,2$ 时为零。这与定理 2.4 的占据数基和推论 2.5 都吻合。等权配分和等于维数，而不是另一个独立的计数对象。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4**

对每个允许的费米占据数 $\boldsymbol k$，令 $\widetilde k_j=1-k_j$。这是 $n$ 粒子占据数与 $d-n$ 粒子占据数之间的双射，因为逐坐标取补两次返回原值；边界 $n=0,d$ 同样适用。记 $E_h(\boldsymbol k)=\sum_j\epsilon_j k_j$，则
$$
E_h(\boldsymbol k)
=E_{\mathrm{fill}}-\sum_j\epsilon_j\widetilde k_j
=E_{\mathrm{fill}}+E_{-h}(\widetilde{\boldsymbol k}).
$$
因此配分和每项提取公共因子 $e^{-\beta E_{\mathrm{fill}}}$ 后，剩余恰为 $-h$ 算子的 $d-n$ 粒子配分和。此处没有改变逆温度的符号。

给定四模式，满占据能量为 $8\varepsilon$，少一个模式的能量分别为 $8\varepsilon,7\varepsilon,5\varepsilon,4\varepsilon$。令 $q=e^{-\beta\varepsilon}$，则
$$
Z_3^-(\beta;h)=q^8(1+q^{-1}+q^{-3}+q^{-4})
=q^4+q^5+q^7+q^8.
$$
若 $\beta=0$，四项均为 $1$，对应四种可能留下的空位。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5**

记旧能量为 $E(\boldsymbol k)$，新能量为 $E(\boldsymbol k)+s k_j$，固定粒子数的允许集合不变。集合有限且非空，所以 $Z(s)>0$，且对任意 $s\in\mathbb R$ 可逐项微分。用 $\mathbb E_s$ 表示新配分和归一化的期望，便有
$$
Z'(s)=-\beta Z(s)\mathbb E_s k_j,\qquad Z''(s)=\beta^2Z(s)\mathbb E_s k_j^2.
$$
从一阶导数除以 $Z(s)$；二阶则用 $(\log Z)''=Z''/Z-(Z'/Z)^2$，得到
$$
\mathbb E_s k_j=-\beta^{-1}(\log Z)'(s),\qquad
\operatorname{Var}_s k_j=\beta^{-2}(\log Z)''(s).
$$

给定两颗玻色粒子的例子，用 $q=1/2$。高能总占据为 $k=0,1,2$ 时，有 $k+1$ 种允许占据，各重 $q^k$，故 $Z(0)=1+2q+3q^2=11/4$。对一个指定高能模式，求平均时其占据数在 $k=1$ 的层相加为 $0+1=1$，在 $k=2$ 的层相加为 $0+1+2=3$。加权分子为 $q+3q^2=5/4$，所以该模式的平均占据数为 $(5/4)/(11/4)=5/11$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1**

$\beta\varepsilon=\log 2$ 给出三种模式的 Boltzmann 因子 $(4,1,1/8)$。在 $z=1/8$ 时，参数为 $(1/2,1/8,1/64)$，各自小于 $1$。由定理 3.2，
$$
\Xi_+=\frac1{(1-1/2)(1-1/8)(1-1/64)}=\frac{1024}{441}.
$$
在 $z=1/4$ 时，参数为 $(1,1/4,1/32)$。只占据第一模式就产生 $1+1+\cdots$，故玻色和发散。费米和为
$$
\Xi_-=(1+1)(1+1/4)(1+1/32)=\frac{165}{64}.
$$
玻色的真正要求为 $z<e^{\beta\epsilon_{\min}}=1/4$，而 $z<1$ 只是最低能量取零时才适用的写法。本题能量零点不同，反例正是 $z=1/4<1$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2**

在 $N=n$ 层，每个允许的占据数都重 $x^n$。由推论 2.5，它们在玻色情形有 $\binom{n+d-1}{d-1}$ 个，在费米情形有 $\binom dn$ 个。分别除以定理 3.2 的配分和，得
$$
\begin{aligned}
\mathbb P_+(N=n)&=\binom{n+d-1}{d-1}(1-x)^d x^n
    &&(0<x<1,\;n\ge0),\\
\mathbb P_-(N=n)&=\binom dn\frac{x^n}{(1+x)^d}
    &&(x>0,\;0\le n\le d).
\end{aligned}
$$
范围外的整数概率为零。第一式是总数的负二项形式，第二式是成功概率 $x/(1+x)$ 的二项分布，两族的支撑并不相同。

由定理 3.5，玻色均值为 $d x/(1-x)$。给定 $M>0$，解得 $x=M/(d+M)\in(0,1)$，于是
$$
\mu=\epsilon+\beta^{-1}\log\!\left(\frac{M}{d+M}\right),\qquad
\operatorname{Var}N=M(1+M/d).
$$
方差来自 $d$ 个独立模式、每个均值为 $M/d$。费米均值为 $dx/(1+x)$；给定 $0<M<d$，解得 $x=M/(d-M)>0$，于是
$$
\mu=\epsilon+\beta^{-1}\log\!\left(\frac{M}{d-M}\right),\qquad
\operatorname{Var}N=M(1-M/d).
$$
注意两个解都是针对相同的给定逆温度 $\beta>0$，且有限的 $\mu$ 达不到取值范围的有限端点。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3**

移能量零点后，总能量改为 $E(\boldsymbol k)+cN(\boldsymbol k)$。若也把 $\mu$ 加上 $c$，则
$$
E(\boldsymbol k)+cN(\boldsymbol k)-(\mu+c)N(\boldsymbol k)=E(\boldsymbol k)-\mu N(\boldsymbol k).
$$
权重逐项保持，因此收敛与否、配分和以及存在时的概率分布都保持。若只改能量，左边把 $\mu+c$ 换成 $\mu$，所得为 $E(\boldsymbol k)-(\mu-c)N(\boldsymbol k)$，所以等价于原能量配以 $\mu-c$。费米模型始终可归一化；若是玻色模型，这个等价只在 $\mu-c<\epsilon_{\min}$ 时给出概率，其他时候两侧的和都发散。

在固定粒子数 $n$ 且存在允许占据的正则模型，每项 Boltzmann 权重同时乘上 $e^{-\beta cn}$，配分和亦乘同一因子。除法归一化时它相消，故不需调任何参数。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4**

在 $N=2$ 层，只可能同时取模式 $(1,2),(1,3),(2,3)$；这里括号列的是占据的模式编号。三种未归一化权重分别为 $x_1x_2=1/6$、$x_1x_3=1/8$、$x_2x_3=1/12$，总和为 $3/8$。条件概率依次是 $4/9,1/3,2/9$。在这个条件下，
$$
\mathbb E[K_1\mid N=2]=4/9+1/3=7/9,\qquad
\mathbb E[K_2\mid N=2]=4/9+2/9=2/3.
$$
两个模式同时被占据恰发生在第一种可能，故 $\mathbb E[K_1K_2\mid N=2]=4/9$，条件协方差为 $4/9-(7/9)(2/3)=-2/27$。这一负值不与无条件独立性冲突，因为条件化只保留了固定总数的层。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5**

若某模式能量 $\epsilon_j>\epsilon_{\min}$，则 $\delta\downarrow0$ 时其 $x_j\to e^{-\beta(\epsilon_j-\epsilon_{\min})}<1$，在定理 3.5 的均值和方差公式中该项都保持有界。只有恰达最低能量的 $g$ 个模式需要放大。它们的 $x_j=e^{-\beta\delta}$，因而对任一这样的模式，
$$
\delta\,\mathbb E K_j=\frac{\delta}{e^{\beta\delta}-1}\longrightarrow\frac1\beta,\qquad
\delta^2\operatorname{Var}K_j
=\frac{\delta^2e^{\beta\delta}}{(e^{\beta\delta}-1)^2}\longrightarrow\frac1{\beta^2},
$$
用到 $(e^y-1)/y\to1$。模式个数有限，分别相加得
$$
\delta\mathbb EN\longrightarrow\frac g\beta,\qquad
\delta^2\operatorname{Var}N\longrightarrow\frac g{\beta^2}.
$$
再将相对标准差写成 $\sqrt{\delta^2\operatorname{Var}N}/(\delta\mathbb EN)$，因此极限为 $1/\sqrt g$。在固定有限模式下，这个极限非零；靠近收敛边界时均值变大，不足以推出相对涨落消失。

</div>


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** $d=2$ 时 $g_2(E)=(4\pi\kappa)^{-1}$。对密度积分换元 $x=z e^{-\beta E}$，有 $dE=-dx/(\beta x)$，且 $n_\sigma(E)=x/(1-\sigma x)$，故
$$
\rho_\sigma\lambda_\beta^{2}=\int_0^z\frac{dx}{1-\sigma x}
=\begin{cases}
-\log(1-z),&\sigma=+1,\\
\log(1+z),&\sigma=-1 .
\end{cases}
$$
于是在密度 $\rho>0$ 下，玻色逸度为 $1-e^{-\rho\lambda_\beta^2}$，费米逸度为 $e^{\rho\lambda_\beta^2}-1$。当玻色逸度趋于一，$-\log(1-z)$ 发散，所以固定温度下没有有限的饱和密度。这不是让零模式本身进入了连续积分，而是零附近一片低能模式的积分发散。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 用 $q_i=\sqrt{\kappa_i}\,k_i$，则 $E=|q|^2$，且 $dk=(\prod_i\sqrt{\kappa_i})^{-1}dq$。球壳计数给出
$$
g(E)=\frac{(4\pi)^{-d/2}}{\Gamma(d/2)\prod_i\sqrt{\kappa_i}}E^{d/2-1}.
$$
亦可逐方向积分高斯，得到
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d} e^{-r\beta E(k)}\,dk
=r^{-d/2}\left(\prod_{i=1}^d\sqrt{4\pi\beta\kappa_i}\right)^{-1}.
$$
故替代 $\lambda_\beta^d$ 的体积尺度是 $\prod_i\sqrt{4\pi\beta\kappa_i}$。态密度只是改了系数，没有改动能量幂次；式 (4.6) 的分部积分仍给 $P_\sigma=2u_\sigma/d$。这里仍按各边长一起改变的定义谈压力，不需要假定任意各向异性的边界变化都等效。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 设 $a=2^{-s}, b=3^{-s}$，$s=d/2$。由 (4.7) 有
$$
r_0=z+\sigma a z^2+bz^3+O(z^4),\qquad
\beta P_\sigma\lambda_\beta^d=z+\frac{\sigma a}2 z^2+\frac{b}3z^3+O(z^4).
$$
第一式的小 $z$ 导数趋于一，可以逐阶反解；对照系数得 $z=r_0-\sigma a r_0^2+(2a^2-b)r_0^3+O(r_0^4)$。代入第二式，
$$
\beta P_\sigma\lambda_\beta^d
=r_0-\frac{\sigma}{2^{s+1}}r_0^2+
\left(4^{-s}-\frac{2}{3^{s+1}}\right)r_0^3+O(r_0^4).
$$
三次系数中的两种统计符号都以 $\sigma^2$ 出现，因而相同。这个比较是固定密度展开后做出的，不等于直接比较固定逸度下的压力。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 令 $x=e^{-\beta(E-\mu)}$，则 $\partial_\mu x=\beta x$。由 (4.2) 得
$$
\partial_\mu\ell_\sigma(E)=\beta n_\sigma(E),\qquad
\partial_\mu n_\sigma(E)=\beta\frac{x}{(1-\sigma x)^2}
=\beta n_\sigma(E)(1+\sigma n_\sigma(E)).
$$
对玻色气体，在任意包含所考查 $\mu$ 的紧负参数区间，$z$ 一致小于一，两个导数分别可用常数乘 $e^{-\beta E}$ 控制；对费米气体，在任意有限的紧 $\mu$ 区间，$1+x\ge1$，同样有该上界。再乘 $g_d(E)$ 可积，所以可以对参数差商使用控制收敛。代回 (4.6) 得所需两式，且 $\partial_\mu n_\sigma(E)$ 在每个有限能量严格为正，$\partial_\mu\rho_\sigma>0$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 对固定 $\beta$，连续费米密度由练习 4.4 严格递增；当 $\mu\to-\infty$ 时用 $n_-(E)\le e^{\beta\mu-\beta E}$ 得极限零，当 $\mu\to+\infty$ 时在 $0<E\le\mu$ 上有 $n_-(E)\ge1/2$，故密度趋于无穷。由连续性得到唯一的 $\mu_\beta$。

设 $v_d$ 为 $d$ 维单位球的体积，定义 $k_{\mathrm F}>0$ 和 $E_{\mathrm F}$ 满足
$$
\rho=\frac{v_d k_{\mathrm F}^d}{(2\pi)^d},\qquad E_{\mathrm F}=\kappa k_{\mathrm F}^2 .
$$
在任一固定 $\mu>0$ 下，费米占据对 $E\ne\mu$ 逐点趋于 $\mathbf 1_{\{E<\mu\}}$，而对 $\beta\ge1$，$E>\mu+1$ 的尾可用 $e^{-(E-\mu)}$ 控制。故密度极限是动量半径 $\sqrt{\mu/\kappa}$ 的球体积除以 $(2\pi)^d$。取两个夹住 $E_{\mathrm F}$ 的固定正化学势，由有限温度下的单调性夹住 $\mu_\beta$，得 $\mu_\beta\to E_{\mathrm F}$。现在对随 $\beta$ 变化的 $\mu_\beta$，在 $E\ne E_{\mathrm F}$ 仍逐点得到球内占据一、球外占据零；有共同的上界控制高能尾，因而能量积分也可取极限。径向积分给
$$
u_0=\frac{\kappa}{(2\pi)^d}\frac{d v_d}{d+2} k_{\mathrm F}^{d+2}
=\frac{d}{d+2}\rho E_{\mathrm F}.
$$
位于球面恰好的占据极限不改变这两个积分，因为球面本身没有体积质量。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $d=3$ 的临界密度为 $(4\pi\beta\kappa)^{-3/2}\zeta(3/2)$。反解得到
$$
\beta_{\mathrm c}=\frac{1}{4\pi\kappa}\left(\frac{\zeta(3/2)}{\rho}\right)^{2/3}.
$$
若 $\beta=2\beta_{\mathrm c}$，则 $\rho_{\mathrm c}(\beta)=2^{-3/2}\rho$，所以剩下的比例是 $1-2^{-3/2}$。在固定总粒子数 $n_L$ 且 $n_L/V\to\rho$ 的正则系综，根据 (5.6)，$N_0/n_L$ 依概率收敛到该常数。巨正则下，调定的是总平均数，$\mathbb E N_0/\mathbb E N\to1-2^{-3/2}$；$N_0/V$ 仍有式 (5.4) 的非退化极限，不能把这个平均比例当作每次抽样的固定比例。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 写 $\delta=2\pi/L$。在 $d=2$，层 $\|j\|_\infty=m$（$m\ge1$）有 $(2m+1)^2-(2m-1)^2=8m$ 个点，且 $m^2\le |j|^2\le2m^2$。取固定的小半径 $r>0$，使 $\beta\kappa r^2\le1$。当 $m\le r/(\sqrt2\,\delta)$ 时整层都在小球里，其单点占据至少为 $C\delta^{-2}m^{-2}$；这是用 $e^{\beta\kappa |\delta j|^2}-1\le(e-1)\beta\kappa|\delta j|^2$。因此除以 $L^2$ 后，小球贡献至少为正数常量乘 $\sum_{m\le r/(\sqrt2\,\delta)}1/m$，与 $\log L$ 同阶。

反过来用 $e^x-1\ge x$，小球的贡献至多为常量乘 $\sum_{m\le r/\delta}1/m$；对小球以外，$1/(e^{\beta\kappa |k|^2}-1)\le(1-e^{-\beta\kappa r^2})^{-1}e^{-\beta\kappa |k|^2}$。引理 4.1 的立方体尾界使这一部分除以体积后保持有界。因此下界与上界同为 $\log L$ 量级。零模式自始至终没有列入计数。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 对任一固定的负化学势，有限个零模式的均值除以体积仍趋于零，所以定理 5.2 的夹逼对激发态不变。零能模式总均值为 $r/(e^{-\beta\mu_L}-1)$；令 $q_L$ 为该均值除以 $V$，则 $q_L\to\rho_0$，且
$$
-\beta\mu_L=\log\left(1+\frac r{Vq_L}\right),
\qquad \beta V|\mu_L|\longrightarrow r/\rho_0 .
$$
每个零模式的占据除以体积，按几何尾概率计算，趋于均值 $\rho_0/r$ 的指数分布。不同模式独立，例如它们的联合 Laplace 变换可逐项取极限，因而总占据除以体积的极限是 $r$ 个同分布独立指数变量之和，即形状参数 $r$、尺度 $\rho_0/r$ 的 Gamma 分布。方差直接从单模式公式得到
$$
\operatorname{Var}\left(\frac{N_{\mathrm{zero}}}{V}\right)
=r\left(\frac{q_L}{rV}+\frac{q_L^2}{r^2}\right)
\longrightarrow \frac{\rho_0^2}{r}.
$$
有限个简并模式分担了占据，尺度化涨落变小，却不会在 $L\to\infty$ 时被消灭。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 固定小半径 $r>0$ 使 $\beta\kappa r^2\le1$。在 $0<|k|\le r$ 上，$e^x-1$ 与 $x$ 同阶，且 $m(k)=(e^{\beta\kappa|k|^2}-1)^{-1}$ 有正下界，因此方差一项 $m(k)(1+m(k))$ 与 $|k|^{-4}$ 同阶。令 $\delta=2\pi/L$，$\|j\|_\infty=q$ 的层有 $\asymp q^{d-1}$ 个格点，且 $q\le |j|\le\sqrt d\,q$。所有 $q\le r/(\sqrt d\,\delta)$ 的层完全包含在小球中，小球也包含在 $q\le r/\delta$ 的层并集中。所以小球内的方差和夹在
$$
c_1 L^4\sum_{1\le q\le c_2 L}q^{d-5}
\quad\text{与}\quad
C_1 L^4\sum_{1\le q\le C_2 L}q^{d-5}
$$
之间，其中各常量为正。小球外，$m(k)(1+m(k))$ 有共同的高斯上界，故由立方体比较，外部和为 $O(L^d)$。最后 $d=3$ 时层和有正下界且有界，$d=4$ 时是调和级数的部分和，$d\ge5$ 时是 $L^{d-4}$ 量级。因此整个方差分别是 $L^4$、$L^4\log L$、$L^d$ 量级，并都有匹配的下界。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 缩写 $\mathbb P=\mathbb P_L^{\mathrm{ex}}$，并记 $p=\mathbb P(A_L)>0$。条件律相对于原律的密度是 $\mathbf 1_{A_L}/p$。总变差（对事件取概率差的绝对值的上确界）等于密度差的 $L^1(\mathbb P)$ 范数的一半，故
$$
\big\|\mathbb P(\,\cdot\mid A_L)-\mathbb P\big\|_{\mathrm{TV}}
=\tfrac12\big[p(1/p-1)+(1-p)\big]=1-p.
$$
也可以直接用事件 $A_L^c$ 达到这个差，再由两侧符号相反得无更大的差。因为 $\rho>\rho_{\mathrm c}(\beta)$，对足够大的 $L$，$n_L-\mathbb E N_{\mathrm{ex}}\ge c V$，其中 $c>0$。切比雪夫不等式给 $1-p\le \operatorname{Var}(N_{\mathrm{ex}})/(c^2V^2)$。结合练习 5.4，这在 $d=3$ 是 $O(L^{-2})$，$d=4$ 是 $O(L^{-4}\log L)$，$d\ge5$ 是 $O(L^{-d})$。这个比较只涉及激发态，且参考的是不含基态的 $\mu=0$ 乘积分布；基态在正则中由粒子数约束决定，在完整巨正则中却有式 (5.4) 的非零尺度涨落。

</div>


## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** $g'(E)=0$，因此 (6.1) 的二次项为零。直接积分得 $I_T=AT\log(1+e^{\mu/T})$，即 $I_T-A\mu=AT\log(1+e^{-\mu/T})$。当 $A\ge0$，有 $0\le I_T-A\mu\le AT e^{-\mu/T}$，对任意实 $A$ 用 $|A|$ 给绝对值上界也成立。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 在 (6.2) 的第一段，括号恰是 $2Tx$。把这个线性项积分延长到无穷后，得到 $\mu^2/2+(\pi^2/6)T^2$。在超出 $\mu/T$ 的部分，实际被积项（含外部的 $T$）是 $T(\mu+Tx)F(x)$，而延长的项是 $2T^2xF(x)$，所以余量恰等于 $T\int_{\mu/T}^\infty(\mu-Tx)F(x)\,dx$。它非正，绝对值至多
$$
T^2\int_{\mu/T}^\infty (x-\mu/T)e^{-x}\,dx=T^2e^{-\mu/T}.
$$
该估计利用的不只是三阶导数有界，而是线性函数在整条积分中的精确抵消。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 对 $g(E)=A\sqrt E$ 在 $\mu=E_{\rm F}$ 使用 (6.1)，得
$$
\rho_T(E_{\rm F})-\rho
=\frac{\pi^2 A}{12\sqrt{E_{\rm F}}}T^2+O(T^4).
$$
对充分小的正 $T$，这高于目标密度。因 $\rho_T(\mu)$ 关于 $\mu$ 严格递增，要把密度压回 $\rho$ 就必须下移 $\mu$。变化方向与定理 6.3 中二次项的负号一致。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 由例 6.2，固定密度等式是 $AT\log(1+e^{\mu/T})=A E_{\rm F}$。解得
$$
\mu(T)=T\log(e^{E_{\rm F}/T}-1)
=E_{\rm F}+T\log(1-e^{-E_{\rm F}/T}).
$$
低温时最后一项为 $-T e^{-E_{\rm F}/T}(1+O(e^{-E_{\rm F}/T}))$，比 $T^2$ 更小。常态密度的导数为零，所以在 Sommerfeld 展开中本来也没有这一阶。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 第四章的 $P=2u/3$ 对这个三维二次色散成立。因此由 (6.3)，
$$
\frac P\rho=\frac25 E_{\rm F}+\frac{\pi^2}{6E_{\rm F}}T^2+O(T^4).
$$
$E_{\rm F}>0$，两项都为正；特别是零温压力没有消失，因为固定非零密度时仍填满一段能量带，而不是把所有粒子放到最低能量。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 所有模式能量相同，只说明 $H=E_0N$，而 $N$ 仍由独立 Bernoulli 的占据数相加，有限参数下 $\operatorname{Var}N>0$。故 $\partial_\mu\mathbb E N>0$。沿固定 $\mathbb E N=n$ 的曲线，$\mathbb E H=E_0n$ 是常数，热容为零；或直接看 (7.3) 的方差被协方差项恰好全扣去。前一个导数在说改变粒子数的共轭参数能改平均数，后一个导数在说平均数被保持后没有其他能量差异可重排。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 取 $\mu=\varepsilon/2$，两个费米占据参数互为 $1-f,f$，故平均粒子数为 $1$，严格单调性保证这是唯一化学势。令 $f=(1+e^{\varepsilon/(2T)})^{-1}$，两模式的权重 $w=f(1-f)$ 相同，故加权均值能量 $\varepsilon/2$，(7.3) 给
$$
C_{\bar N}=\frac{\varepsilon^2}{2T^2}f(1-f)
\sim \frac{\varepsilon^2}{2T^2}e^{-\varepsilon/(2T)}.
$$
正则系综只允许一个模式被占据，较高能量态的概率为 $f_{\rm c}=(1+e^{\varepsilon/T})^{-1}$。因此 $C_{\rm can}=(\varepsilon^2/T^2) f_{\rm c}(1-f_{\rm c})\sim (\varepsilon^2/T^2)e^{-\varepsilon/T}$，指数尺度确实不同。不是把两体系都限制到 $N=1$ 后才得出这个差异；第一个体系只固定了均值。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 同时平移 $E_j,\mu$ 保持差 $E_j-\mu$ 不变，因此所有 $f_j,w_j$ 及平均粒子数不变，原 $\mu(T)$ 曲线整体平移 $c$。加权均值能量 $\bar E_w$ 也同移 $c$，所以 (7.3) 的加权平方差和不变。也可看新总能量为 $H+cN$，固定平均数下所加的平均能量 $cn$ 是常数，对温度的导数为零。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 直接对积分求 $\mu$ 偏导，得 $\partial_\mu\rho_T=L_0/T$（在目标曲线上取值）。命题 7.3 的极限给 $L_0/T\to g(E_{\rm F})$。偏导是在固定 $T$ 下略调化学势，因而允许粒子密度发生变化；沿目标曲线改变 $T,\mu$ 时，两项导数恰好抵消，$\rho$ 沿这条曲线恒定。不能把沿曲线的零变化当成偏导也为零。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 写 $w_j=W((E_j-\mu(T))/T)$，其中 $W(x)\le e^{-|x|}$。能隙条件给 $w_j\le e^{-\eta/T}$。由于模式数与能量固定有限，(7.3) 的括号在零与 $\sum_jE_j^2w_j$ 之间，故得所需界。三维连续态密度在费米能附近为正，任意窄的费米面带仍有模式可贡献，不能有这个固定正能隙；前者的贡献是积分体积量级 $T$，两结论针对不同的谱极限。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** $K_{11}=K_{22}=(3/4+1/4)/2=1/2$，$K_{12}=K_{21}=(3/4-1/4)/2=1/4$。两个位置全占据的概率是行列式 $1/4-1/16=3/16$。各自均值都是 $1/2$，协方差为 $3/16-1/4=-1/16$。全占据的概率也可在模式端独立计算为 $(3/4)(1/4)$，因为两个粒子时位置上没有别的结果。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 此时 $K=uu^*$，故 $K_A=u_Au_A^*$。若 $u_A\ne0$，$u_A$ 是唯一非零谱方向，特征值 $\lambda=\|u_A\|_2^2=\sum_{x\in A}|u_x|^2$，其他方向的特征值皆零。因此 $N_A\sim\operatorname{Bernoulli}(\lambda)$，其方差 $\lambda(1-\lambda)$。若 $u_A=0$（包括窗口为空），限制核没有非零特征值，计数恒为零。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** $K=K^*=K^2$ 给出 $K_{xx}=\sum_yK_{xy}K_{yx}=\sum_y|K_{xy}|^2$。去掉 $y=x$ 项得到 $\sum_{y\ne x}|K_{xy}|^2=K_{xx}(1-K_{xx})=\operatorname{Var}(n_x)$；由 (8.2) 可知所求协方差和是其相反数。也就是说，单个位置与总粒子数的协方差为零。这与投影核的全部特征值均为零或一对应：总粒子数恒等投影秩。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 对 $x,y\in\{0,1,2\}$，
$$
K_{xy}=\frac13\left(1+\frac12e^{2\pi i(x-y)/3}\right).
$$
对角元是 $1/2$；$x\ne y$ 时余弦为 $-1/2$，故 $|K_{xy}|^2=(1+1/4-1/2)/9=1/12$。一对同时占据的概率是 $1/4-1/12=1/6$。全环的谱是已给出的 $(1,1/2,0)$，因此总数是 $1+\operatorname{Bernoulli}(1/2)$，等概率取一和二。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 对 $A\subset R$，把 $x$ 排在首位，由 (8.1) 及块行列式消元，
$$
\mathbb P(A\subset X\mid n_x=1)=\frac{\det K_{A\cup\{x\}}}{p}
=\det\left(K_A-\frac{K_{A,x}K_{x,A}}p\right).
$$
这恰是新核在 $A$ 上的子式。对任一 $R$ 上的向量 $b$，把它和 $x$ 处的标量 $a=-K_{x,R}b/p$ 组成向量，则原核的二次型是 $b^*(K_R-K_{R,x}K_{x,R}/p)b$，故它非负。同时减去的是正半定秩至多一的矩阵，所以新核不超过 $K_R\le I$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $K(0)=1/2$、$K(1)=1/\pi$、$K(2)=0$，所以由 (9.2)，两个方差分别是 $1/2-2/\pi^2$ 和 $3/4-4/\pi^2$。位置 $0,1$ 同时占据的概率为 $1/4-1/\pi^2$；除以 $\mathbb P(n_0=1)=1/2$，得到条件概率 $1/2-2/\pi^2$，低于无条件概率 $1/2$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 全环的 $K_L$ 投向恰被填满的 $2m_L+1$ 个正交频率；谱中这许多个一，其余为零。式 (8.3) 给生成函数 $t^{2m_L+1}$，所以总数没有随机性，方差为零。式 (9.4) 先让 $L$ 趋于无穷而保持窗口长度不变，随后在所得的极限分布中才让窗口增长；取整个环不是这种次序。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 若 $r\ne0$，$\sin(\pi(1-\alpha)r)=-(-1)^r\sin(\pi\alpha r)$；对 $r=0$，核值为 $1-\alpha$。记窗口上的 $D_{xx}=(-1)^x$，可逐项看出
$$
K_{1-\alpha,A}=D(I-K_{\alpha,A})D .
$$
因此两者谱的对应是 $\lambda_j\mapsto1-\lambda_j$。在填充率 $\alpha$ 下，窗口空位数 $\ell-N_\ell$ 按 (8.3) 是参数 $1-\lambda_j$ 的独立伯努利和；在填充率 $1-\alpha$ 下，粒子数也是同一分布。这里说的是窗口计数，不需要给每个独立谱变量指定一个位置。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 固定任一 $\ell$，有限压缩矩阵的极限仍满足 $0\le K_{\alpha,A}\le I$。式 (8.3) 随有限环取极限，给独立伯努利变量 $B_{\ell j}$ 的和与 $N_\ell$ 同分布，参数为有限窗口压缩谱。令 $X_{\ell j}=B_{\ell j}-\mathbb E B_{\ell j}$，则 $\sum_j\operatorname{Var}X_{\ell j}=\sigma_\ell^2=\operatorname{Var}N_\ell\to\infty$，且 $|X_{\ell j}|\le1$。对每个 $\epsilon>0$，当 $\ell$ 大到 $\epsilon\sigma_\ell>1$ 时，所有 Lindeberg 尾项 $\mathbb E[X_{\ell j}^2\,1_{\{|X_{\ell j}|>\epsilon\sigma_\ell\}}]$ 恒零。因此 Lindeberg 定理适用；再用均值 $\alpha\ell$ 得所求标准正态极限。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** $\int f=a$，$\int f^2=a^2+b^2/2$，所以线性项为 $\ell(a(1-a)-b^2/2)$。傅里叶积分给 $K_f(0)=a$、$K_f(1)=K_f(-1)=b/2$，其他系数零。因为 $\min(1,\ell)=1$，跨界项恒为 $2(b/2)^2=b^2/2$。故
$$
\operatorname{Var}(N_\ell)=\ell a(1-a)-\frac{\ell-1}{2}b^2.
$$
特取 $\ell=1$，仅剩一处的伯努利方差 $a(1-a)$，亦可直接核对。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $|j|^2=4$，$c_j=1/4$；几何尾为 $\exp(-4m/L^2)$。中心化后除以 $L^2$ 的极限为 $(E_j-1)/4$，均值零、方差 $1/16$。直接从 $\operatorname{Var}K=e^{-4/L^2}/(1-e^{-4/L^2})^2$ 除以 $L^4$ 并令 $L$ 增大，也得 $1/16$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 壳层 $r$ 有 $24r^2+2$ 个点，且各 $c_j^2\le\gamma^{-2}r^{-4}$，故尾不超过常数乘 $\sum_{r>R}r^{-2}\le C/R$。在四维壳层，点数是 $(2r+1)^4-(2r-1)^4=64r^3+16r$，并有 $|j|\le2r$，所以平方和每层至少为正数常数乘 $r^{-1}$。因而四维平方和发散，不能用相同的方法得到这个尺度的均方极限。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 三维整格的单位向量共有 $6$ 个（一个坐标为 $\pm1$，其余为零），彼此独立，各 $c_j=1/\gamma$。总方差 $6/\gamma^2$，中心三阶矩为 $6\cdot2/\gamma^3=12/\gamma^3>0$。高斯的中心三阶矩为零，故这个有限部分已经不是高斯。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 写 $A_L=\{Y_L\le(n_L-a_L)/L^2\}$，则 $\mathbb P(A_L)\to1$，且无条件 $\mathbb E Y_L=0$。于是
$$
|\mathbb E(Y_L\mid A_L)|=\frac{|\mathbb E(Y_L\mathbf1_{A_L^{\rm c}})|}{\mathbb P(A_L)}
\le\frac{\|Y_L\|_2\sqrt{\mathbb P(A_L^{\rm c})}}{\mathbb P(A_L)}\to0.
$$
正则下缩放的凝聚中心差等于负的这个期望，所以趋零。由 Slutsky 定理，两种中心化的分布极限都是 $-Z$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 例如数列 $a_L=\rho_{\rm c}L^3+L^{5/2}$ 满足密度极限，却有 $(a_L-\rho_{\rm c}L^3)/L^2=L^{1/2}$ 发散。若该差实际收敛至 $\kappa_0$，把 $n_L-a_L$ 换成 $n_L-\rho_{\rm c}L^3$ 作中心，要从原变量再减去该差。因此 (10.4) 的极限变为 $-Z-\kappa_0$ 而不是同一个中心律。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $a_L/L^3\to\rho_{\rm c}>0$，故 $a_L+\lambda L^2$ 最终为正且趋无穷；取整误差绝对值小于一，除以 $L^2$ 后消失，故 $\lambda_L\to\lambda$。在参考乘积分布下，即使所有激发模式都空也有正概率：几何零占据概率的乘积为 $\prod_{j\ne0}(1-e^{-\gamma|j|^2/L^2})>0$。对固定 $L$，指数级数之和有限，有限个较大项乘积为正，而其余项的负对数由常数乘指数项控制，故整个积不为零。这个空配置满足 $S_L=0\le n_L$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $W_\lambda-\lambda$ 的规律为 $-Z$ 条件在 $Z\le\lambda$ 上。随着 $\lambda\to+\infty$，这个条件事件的概率趋一，因此对有界连续测试函数，条件期望与无条件期望的差趋零，得极限 $-Z$。固定有限 $\lambda$ 时事件概率严格小于一；这说明两种不同的参数极限，而不是否定有限窗口内的截断。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 若 $t<0$，分布函数为零；若 $t\ge0$，用 (11.2) 得 $1-F_Z(\lambda-t)/F_Z(\lambda)$。在 $t=0$ 右式也为零，且无阈值原子，故没有跳跃。由定理 11.2，$N_0/L^2$ 的分布收敛，因而这组归一随机变量紧；再除以 $L$，便有 $N_0/L^3$ 依概率趋零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 公式是 $\mathbb EW_0=\mathbb E[-Z\mathbf1_{\{Z\le0\}}]/F_Z(0)$。命题 11.1 给 $\mathbb P(Z<-1)>0$，因此分子大于零；$Z$ 有有限二阶矩，故绝对一阶矩有限，再除以正的分母仍有限。未截断前，$Z$ 的两侧期望抵消；去掉正半轴以后没有这一抵消。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 截断事件等于 $E\le1$，输出 $W=1-E$。于是当 $0\le t<1$，
$$
\mathbb P(W>t)=\frac{1-e^{-(1-t)}}{1-e^{-1}},
$$
$t\ge1$ 时为零。条件均值 $\mathbb E(E\mid E\le1)=(1-2/e)/(1-1/e)=(e-2)/(e-1)$，所以 $\mathbb EW=1/(e-1)$。替身只有一个指数成分，支持的左端是 $-1$；真实 $Z$ 是平方可和但系数和发散的中心化级数，左尾没有有限端点，不能以这条显式的短支持存活函数代替真实答案。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 常数占据函数的 Fourier 系数只有 $K_0(0)=1/2$ 非零，所以窗口核是 $(1/2)I_\ell$。第八章的生成多项式是 $(1+(t-1)/2)^\ell=((1+t)/2)^\ell$，故 $N_\ell$ 服从二项分布 $\operatorname{Bin}(\ell,1/2)$，方差为 $\ell/4$，没有边界项。进一步，核对角使第八章多点生成式的行列式因子逐位置分解，说明这些位置占据联合独立。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 色散满足 $\varepsilon(k+\pi)=-\varepsilon(k)$，而 $f(u)+f(-u)=1$，所以两处占据概率相加为一。均匀积分给 $\rho_\beta=1/2$。用 $k\mapsto k+\pi$ 在 Fourier 积分中换元并用周期性，
$$
K_\beta(r)=(-1)^r(\mathbf 1_{\{r=0\}}-K_\beta(r)).
$$
故任何非零偶数 $r$ 都有 $K_\beta(r)=0$。奇数指标的关系只是恒等式，不能从这条对称性断言它为零。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 占据函数偶对称，故 $K_\beta(1)$ 等于 $p_\beta(k)\cos k$ 的平均。把 $\cos k>0$ 的半圈与其平移 $\pi$ 的半圈配对，成对项等于 $[p_\beta(k)-p_\beta(k+\pi)]\cos k$，其中括号严格正（$\mu=0,\beta>0$ 时此处 $p_\beta(k)>1/2$），故 $K_\beta(1)>0$。两格方差等于两个单点方差之和加两倍协方差，即 $1/2-2|K_\beta(1)|^2$。由高温展开 $K_\beta(1)=\beta/4+O(\beta^3)$，它变成 $1/2-\beta^2/8+O(\beta^4)$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 从 $\ell$ 到 $\ell+1$，函数 $\min(r,\ell)$ 只有在 $r\ge\ell+1$ 时增加一，故
$$
V_\beta(\ell+1)-V_\beta(\ell)
=\chi_\beta+2\sum_{r\ge\ell+1}|K_\beta(r)|^2 .
$$
每增加一格，尾和删掉一项非负数，因此增量不增。由于核的平方尾和趋零（可用定理 12.1 或 Parseval），极限是 $\chi_\beta$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 由 (12.3)，大窗口每格方差的极限为 $\chi_\beta$，边界截距为 $b_\beta$。代入 $\mu=1$ 得前者 $1/4-3\beta^2/16+O(\beta^4)$、后者 $\beta^2/8+O(\beta^4)$。无限链上非最近邻系数 $K_\beta(r)$（$|r|\ge2$）只能来自 $O_{C^1}(\beta^3)$ 的误差；其平方加上跨界权重 $r$ 的和仍不超过乘 $r^2$ 的加权平方和，后者是 $O(\beta^6)$。因此 $\beta^2$ 阶边界项全来自两侧的最近邻对。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 半填充的 $v_F=2$，所以 $\chi_\beta\sim1/(2\pi\beta)$。当 $0<\gamma\le1$，体积项 $\ell\chi_\beta=O(1)$，而 $\log\min(\ell,\beta)=\gamma\log\beta+o(1)$，故 $V_\beta(\ell)\sim(\gamma/\pi^2)\log\beta$。当 $\gamma>1$，体积项等价于 $\beta^{\gamma-1}/(2\pi)$，比边界的 $O(\log\beta)$ 大，所以方差等价于该幂次项。这两个结论均保留了精确热体积项再比较，不需对任意窗口声称它的绝对截断误差有界。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 随 $\beta$ 增大，$\ell>\beta$，边界项除以 $\log\beta$ 趋 $1/\pi^2$。而 $\ell\chi_\beta/\log\beta\to c/(\pi v_F)$，因 $\ell/(\beta\log\beta)\to c$ 和 $\beta\chi_\beta\to1/(\pi v_F)$。所以极限为 $c/(\pi v_F)+1/\pi^2$。第一份来自未全占据的模式，第二份来自跨区间边界的负相关。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 色散在带底的距离为 $2(1-\cos k)$。用偶性只积 $k\in[0,\pi]$，令 $u=k\sqrt\beta$，得
$$
\sqrt\beta\,\chi_\beta
=\frac1\pi\int_0^{\pi\sqrt\beta}
 f(2\beta(1-\cos(u/\sqrt\beta)))\,[1-f(2\beta(1-\cos(u/\sqrt\beta)))]\,du .
$$
对固定 $u$，括号中的能量变量趋 $u^2$。又 $2(1-\cos k)=4\sin^2(k/2)\ge4k^2/\pi^2$，故把被积函数在积分上端之外延为零，整体由可积的 $e^{-4u^2/\pi^2}$ 控制。控制收敛给极限 $\pi^{-1}\int_0^\infty f(u^2)(1-f(u^2))\,du$，有限且严格正。这处的 $\chi_\beta$ 按 $\beta^{-1/2}$ 缩小，不是带内的 $\beta^{-1}$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 半填充的 $\sin^2(\pi r/2)$ 在奇数为一、偶数为零，和为 $H_m-\tfrac12 H_{\lfloor m/2\rfloor}$。用 $H_m=\log m+\gamma_{\rm E}+o(1)$，得到 $\tfrac12\log m+\tfrac12(\gamma_{\rm E}+\log2)+o(1)$。这是零温核在人工截断处的和；定理 13.2 以它近似真正热核时，把近热长度的替换误差和更远的尾部只估成 $O(1)$。这些正可能改变常数项，所以不能用这个计算宣称已得到 $b_\beta$ 的精确常数。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 由第八章，窗口数的分布等同于相互独立的伯努利变量之和，参数是该窗口核的特征值。对每对 $\beta,\ell$ 重新构成一行。由 (13.2) 与 $\chi_\beta\ge0$，行总方差至少为 $\pi^{-2}\log\min(\ell,\beta)-C_\mu$，趋于无穷。每项中心化的绝对值至多一；给定任意 Lindeberg 阈值 $\delta>0$，充分长的行中，$\delta\sqrt{V_\beta(\ell)}>1$，所以超阈项的贡献完全为零。由三角阵中心极限定理，
$$
\frac{N_\ell-\ell\rho_\beta}{\sqrt{V_\beta(\ell)}}\ \Longrightarrow\ \mathcal N(0,1).
$$
这里中心与方差都用该行的真实值，并未把双极限的取法偷偷固定成某一种尺度。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 把每项写成 $R^{-4}|j/R|^{-4}$。这是对固定壳 $1<|x|\le2$ 的普通 Riemann 和，被积函数远离零，两个壳边界的 Lebesgue 测度皆为零。因此极限为 $\int_{1<|x|\le2}|x|^{-4}dx=|S^3|\log 2=2\pi^2\log 2$。若只相减两个未知的有界余项，并不能确定差的极限。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 这个壳有八个模式，每个方差为 $L^4/\gamma^2+O(1)$。除以定理给出的 $B_L^2$ 得比值 $4/(\pi^2\log L)+O((\log L)^{-2})$。即使这些模式分别具有最大的方差，合起来的占比仍趋零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 对截断 $\delta L$ 用引理，得方差为 $(2\pi^2/\gamma^2)L^4\log(\delta L)+O(L^4)$，除以全方差后趋于一。若 $R$ 固定，和只有有限项，每项为 $O(L^4)$，总量也是 $O(L^4)$，除以含对数的全方差则趋零。两种截断不能交换：前者的模式数仍随体积增长。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 对每个有限 $M>0$，事件 $|(S_L-a_L)/L^2|\le M$ 等于 $|(S_L-a_L)/B_L|\le M L^2/B_L$。右侧阈值趋零。先用任一固定 $\varepsilon>0$ 的闭区间 $[-\varepsilon,\varepsilon]$ 控制其概率上极限，再使 $\varepsilon$ 趋零，标准正态在零点无原子，给出概率极限为零。因此不是紧序列。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 设 $q=e^{-u}$，生成函数为 $(1-q)/(1-qz)$。在 $z=1$ 处取一、二、三阶导数得前三级下降阶乘矩 $q/(1-q),2q^2/(1-q)^2,6q^3/(1-q)^3$。由 $K^3=K(K-1)(K-2)+3K(K-1)+K$ 得 $\mathbb EK^3=q(1+4q+q^2)/(1-q)^3$。当 $u>\gamma$，分母有正下界；再用 $\|K-\mathbb EK\|_3\le2\|K\|_3$，中心三阶绝对矩 $\le C_\gamma e^{-u}$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 对 $z<1$ 的幂级数逐项求导，得 $\rho'(z)=(\pi/\gamma)^{d/2}\sum_{\ell\ge1}z^{\ell-1}\ell^{1-d/2}$。各项随 $z$ 增大，可取单调极限。$d\ge5$ 时它恰等于有限的 $\sigma_d^2$；$d=3,4$ 时该幂和发散。密度的饱和值是否有限，只需原级数收敛；其斜率对应额外一阶涨落权重，是更强的要求。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 四维粒子数窗口的尺度为 $B_L\sim(\sqrt{2\pi^2}/\gamma)L^2\sqrt{\log L}$，除以体积 $L^4$ 后为同一系数乘 $L^{-2}\sqrt{\log L}$。五维相应为 $\sigma_5 L^{5/2}$ 和 $\sigma_5 L^{-5/2}$。固定同样的 $L$ 变大，后者除以前者的比值趋零，故五维密度窗口更窄。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** $W_0=-G\mid G\le0$，对 $t>0$ 密度为 $2\phi(t)$，负半轴密度为零，零点无原子。由 $\Phi(0)=1/2,\phi(0)=1/\sqrt{2\pi}$ 得均值 $\sqrt{2/\pi}$、方差 $1-2/\pi$。虽然原来的 $G$ 对称，保留负侧后再翻转已成为非负的半正态，均值不再为零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 有 $n_L-a_L=(\rho-\rho_{\rm c}+o(1))L^d$，而两个维数范围都满足 $B_L=o(L^d)$，故 $\lambda_L\to+\infty$。被拒掉的参考概率消失，得到 $(N_0-(n_L-a_L))/B_L\Rightarrow\mathcal N(0,1)$。中心是 $n_L-a_L$；把其中的 $a_L$ 换成其体积主阶仍须另作误差证明。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 减去两个已给的收敛式得到 $\lambda_L\to c-b$。所以 $t\ge0$ 时的极限尾为 $\Phi(c-b-t)/\Phi(c-b)$。用 $c$ 当成窗口参数会错过有限盒中心的平移；只有在进一步知道 $b=0$ 时才可以直接填 $c$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 只有三个许可配置，分别只占据一个能级，其相对权重为 $w_1,w_2,w_3$。设 $W=w_1+w_2+w_3$，则第 $j$ 个能级被占的概率是 $w_j/W$。两个能级不能同时为一，故第一、第二占据的协方差等于 $-w_1w_2/W^2$。在巨正则配置概率上，这三个许可配置的共同因子 $\zeta/\prod_j(1+\zeta w_j)$ 被约掉，正则结论不随 $\zeta$ 变。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 置 $p=N/m$，所有 $p_j=p$，故 $\zeta=p/[w(1-p)]$，$V=mp(1-p)$。于是（16.3）右侧为
$$
\frac{w^N p^{-N}(1-p)^{-(m-N)}}{\sqrt{2\pi m p(1-p)}} .
$$
因为 $N,m-N$ 都趋无穷，用 Stirling 公式展开 $m!/(N!(m-N)!)$ 得分母 $\sqrt{2\pi m p(1-p)}$，主要幂因子为 $m^m/[N^N(m-N)^{m-N}]=p^{-N}(1-p)^{-(m-N)}$，再乘 $w^N$ 即得同式。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 第一种情形 $p\sim m^{-1/3}\to0$，但 $V=N(1-p)\sim m^{2/3}\to\infty$，所以（16.2）和局部极限给任意固定块的条件近似。若 $N=1$，则 $V=1-1/m\to1$；精确点概率 $\Pr(S=1)=(1-1/m)^{m-1}\to e^{-1}$，并非中心格点正态值 $1/\sqrt{2\pi}$。说明方差发散条件在此确实有用；这个反例不是说所有低方差情形下的固定块近似都必然失败。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 正则分布在所有 $N$ 元子集上等概率。置 $p=N/m$，一项被占的概率是 $p$，不同两项都被占的概率是 $N(N-1)/[m(m-1)]$。故协方差为
$$
\frac{N(N-1)}{m(m-1)}-p^2=-\frac{p(1-p)}{m-1}.
$$
它总非正，且绝对值至多 $1/[4(m-1)]$。所以有限系统中两占据确不独立，但对固定块的可见差随尺寸变大趋零。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 删除 $A$ 损失的方差至多 $|A|/4$，因此 $V_B/V\to1$。所有 $y$ 的目标格点与 $\mathbb ES_B$ 相差至多 $|A|=o(\sqrt V)$，故引理（16.1）给 $\sqrt{V_B}\Pr(S_B=N-s_y)\to\varphi(0)$ 一致成立。分母的 $\sqrt V\Pr(S=N)$ 也趋于 $\varphi(0)>0$，于是 $\sup_y|r(y)-1|\to0$，其中 $r$ 为（16.2）的概率比。总变差等于 $\tfrac12\sum_y\Pr(Y_A=y)|r(y)-1|$，不超过 $\tfrac12\sup_y|r(y)-1|$。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 此时 $x_2=-x_1$，指数里的平方项合成 $x_1^2(1/\theta+1/(1-\theta))=x_1^2/[\theta(1-\theta)]$。正态极限方差为 $\theta(1-\theta)$。第二块的中心化误差恰好是第一块的相反数，所以协方差为 $-\theta(1-\theta)$，不是某种可独立设定的相关参数。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 置 $p=N/m$。单模方差为 $p(1-p)$，不同两模式协方差为 $-p(1-p)/(m-1)$。相加得块总数方差
$$
kp(1-p)-\frac{k(k-1)}{m-1}p(1-p)
=\frac{k(m-k)}{m-1}p(1-p).
$$
独立系综总方差 $V=mp(1-p)$；结果除以 $V$、再令 $k/m\to\theta$，得 $\theta(1-\theta)$。这就是定理 17.1 对第一块的条目。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 因 $D^{-1}u=\mathbf1$、$\mathbf1^Tu=1-\theta_r$，将两矩阵相乘得
$$
I-\mathbf1u^T+\mathbf1u^T/\theta_r-(1-\theta_r)\mathbf1u^T/\theta_r=I .
$$
要算行列式，写 $D-u u^T=D^{1/2}(I-ww^T)D^{1/2}$，其中 $w=D^{1/2}\mathbf1$。$I-ww^T$ 在 $w$ 的正交补上特征值为一，在 $w$ 方向特征值为 $1-\|w\|^2=\theta_r$。故协方差的行列式是 $(\prod_{j<r}\theta_j)\theta_r$，从而正态密度的分母与（17.2）一致。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 将向量 $(1/5,1/5,3/5)^T$ 代入得
$$
C=\frac1{25}\begin{pmatrix}4&-1&-3\\-1&4&-3\\-3&-3&6\end{pmatrix}.
$$
差的方差是 $(4+4+2)/25=2/5$，和的方差是 $(4+4-2)/25=6/25$。独立时这两个量的方差都为 $2/5$；只有差的系数在 $\theta$ 加权下均值为零，因而它保留了原方差。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 令 $\bar u=\sum_j\theta_j u_j$，再写 $u=v+\bar u\mathbf1$，则 $\sum_j\theta_jv_j=0$。在独立极限下，常量部分与加权零均值部分的协方差为零，二者方差分别为 $\bar u^2,\sum_j\theta_jv_j^2$。固定总数时 $\bar u\sum_jX_j=0$，留下的方差正是后一项。因每个 $\theta_j>0$，后一项为零只在 $v=0$ 时发生，即 $u$ 是常量向量。故唯一零方向是固定总数的那个方向。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** $a_1=3/2,a_2=5/4,a_3=9/8$。占据数和直接给 $Z_1=1+1/2=3/2,Z_2=1+1/2+1/4=7/4,Z_3=1+1/2+1/4+1/8=15/8$。递推中 $2 Z_2=(3/2)^2+5/4=7/2$；$3 Z_3=(3/2)(7/4)+(5/4)(3/2)+9/8=45/8$，完全一致。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 三种类型分别是三个一循环、一个一循环与一个二循环、一个三循环。未归一权依次为 $a_1^3/3!=9/16$、$a_1a_2/2=15/16$、$a_3/3=3/8$；其和为 $15/8$。除以 $Z_3$ 得概率 $3/10,1/2,1/5$。因对应的 $C_1$ 值依次为三、一、零，其期望为 $9/10+1/2=7/5$。由 (18.4) 也得 $a_1Z_2/Z_3=(3/2)(7/4)/(15/8)=7/5$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 所有权为一时每个占据向量的权为一，向量个数由将 $n$ 个对象分入 $d$ 个有序盒的非负整数解数给出 $Z_n=\binom{n+d-1}{d-1}$。当 $d=1$ 时，$Z_n=1$、每个 $a_l=1$，故 $\mathbb E_n C_l=1/l$（$l\le n$）。排列迹的全部排列权也都为一，归一后得到均匀排列。某个排列中长度为 $l$ 的循环总共含 $lC_l$ 个编号，均匀排列对子编号的置换对称保证每个编号位于此类循环的概率相同，因此编号一所在循环长度恰为 $l$ 的概率是 $\mathbb E_n(lC_l)/n=1/n$。当 $n\ge1$ 时这一长度在一到 $n$ 上均匀。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** $Z_n=w^n$、$a_l=w^l$，故 $n\ge1$ 时 $\mathbb E C_1=1$，且 $n\ge2$ 时 $\mathbb E(C_1)_2=1$。所以 $\operatorname{Var}(C_1)=1+1-1^2=1$。若 $n\ge2$，则 $\mathbb E C_2=1/2$；当 $n\ge3$，(18.4) 给 $\mathbb E(C_1C_2)=1/2$，从而协方差零。因此指定的 $n=3$ 与 $n\ge4$ 两种情形均为零，但 $n=3$ 时二者绝不独立：$C_1=3$ 与 $C_2=1$ 分别有正概率却不能同时发生。事实上 $n=2$ 时无一、二循环同时存在，协方差为 $-1/2$。零协方差不等于独立。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 对 $0\le t\le1$，独立 Poisson 变量的生成函数乘积给
$$
 \begin{aligned}
 \mathbb E t^S
 &=\exp\left(\sum_{l\ge1}\frac{a_l z^l}{l}(t^l-1)\right)\\
 &=\frac{\mathcal Z(zt)}{\mathcal Z(z)}
  =\prod_{j=1}^d\frac{1-zw_j}{1-ztw_j}.
 \end{aligned}
$$
有限部分乘积到无限部分的极限由 $S$ 几乎必有限及有界收敛保证。每个因子恰是几何占据变量（分布为 $\mathbb P(k)=(1-zw_j)(zw_j)^k$）的生成函数。因此总长度与几何占据总数同分布（由生成函数的系数唯一性）。但在总长度为 $n$ 的条件下，一个长度的循环选择会占用其他长度的预算。例如 $n=2$ 时两个一循环与一个二循环对应的两个事件均有正概率却互斥。因此该条件化不保持一般的独立性。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 几何分布的概率为 $\eta^k/(1+\eta)^{k+1}$，故前三个概率为 $1/3,2/9,4/27$。由 (19.4)，一次矩为 $\eta=2$，二阶下降阶乘矩为 $2\eta^2=8$，与条件 Poisson 的指数强度矩 $\mathbb E|G|^2=2,\mathbb E|G|^4=8$ 一致。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 直接乘矩阵得 $K=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。令 $v_j=1-t_j$，则生成函数的分母为
$$
 \det(I+K\operatorname{diag}(v_1,v_2))
  =(1+2v_1)(1+2v_2)-v_1v_2
  =1+2v_1+2v_2+3v_1v_2.
$$
所以取倒数即为生成函数。两处均值均为二、方差均为 $2+2^2=6$，不同处的协方差为 $|K_{12}|^2=1$（正号）。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 恒久式中的恒等置换给三条对角元乘积，三个交换各给一对共轭非对角项与剩下一条对角元，两个三循环给互为共轭的两项。合并得
$$
 \begin{aligned}
 \mathbb E N_iN_jN_k
 &=K_{ii}K_{jj}K_{kk}+K_{ii}|K_{jk}|^2
  +K_{jj}|K_{ik}|^2+K_{kk}|K_{ij}|^2\\
 &\quad+2\operatorname{Re}(K_{ij}K_{jk}K_{ki}).
 \end{aligned}
$$
最后一项依赖三条复数矩阵元的相位组合，未被三对协方差（只给绝对值平方）记录；即使无需区分相位，也还有三均值的乘积项，所以不能简单地对协方差求和。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 编号列表为 $1,1,2$，恒久式对应矩阵
$$
 M=\begin{pmatrix}2&2&1\\2&2&1\\1&1&2\end{pmatrix}.
$$
最后一行若选第三列，剩下前两列的两种匹配各贡献 $2\cdot2\cdot2=8$；最后一行若选第一或第二列，每种还各有两个匹配，每项贡献 $1\cdot2\cdot1=2$。因此恒久式为 $16+8=24$。利用练习 19.2，位置基的总方差为 $6+6+2\cdot1=14$；能量基的两个独立几何模式方差为 $3+9=12$ 与 $1+1=2$，总方差也为十四。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 将 (19.5) 的方差、协方差在 $A$ 上求和，得到 $\sum_{j\in A}K_{jj}+\sum_{j,k\in A}|K_{jk}|^2=\operatorname{tr}K_A+\operatorname{tr}(K_A^2)$，因 $K_A$ 厄米。由 (19.3)，将 $A$ 的全部位置参数取同一个 $t$、其余取一，再按 $A$ 与其补集作分块，矩阵成为块三角形，总数生成函数为
$$
 \det(I_A+(1-t)K_A)^{-1}
 =\prod_{\ell=1}^{|A|}[1+\lambda_\ell(1-t)]^{-1}.
$$
每个因子是均值 $\lambda_\ell$、分布为 $\mathbb P(k)=\lambda_\ell^k/(1+\lambda_\ell)^{k+1}$ 的几何变量的生成函数，所以总数与这些几何变量独立相加所得变量同分布。若特征值为零，因子恒一、变量确定为零，也符合该表达。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** $d=2$ 的概率单纯形可以只用 $p_1\in[0,1]$ 参数化，其中 $p_2=1-p_1$。引理20.1 的常数密度为 $(d-1)!=1$，即 $p_1$ 均匀分布在 $[0,1]$。根据整数矩公式，
$$
 \mathbb E p_1^3p_2^2=\frac{1!3!2!}{6!}=\frac1{60}.
$$
也可以直接积分 $\int_0^1p^3(1-p)^2dp=1/4-2/5+1/6=1/60$，得到相同结果。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 四个占据数组为 $(3,0),(2,1),(1,2),(0,3)$，等能玻色态的维数 $D_3=4$，故各有概率 $1/4$。三个独立模式选择的第一模式计数服从二项分布 $\mathrm{Binomial}(3,1/2)$，因此
$$
 \mathbb P(K_1=0)=1/8,\qquad
 \mathbb P(K_1=1)=3/8.
$$
而在等能玻色态中这两个事件概率均为 $1/4$。差异来自独立选择模型中有序排列的数目，而玻色态对不同占据向量等权。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 原四粒子态在三模式对称空间中维数为 $D_4=\binom62=15$。迹出两个张量因子，根据定理20.2 得到 $\Pi_2/D_2$，其中 $D_2=\binom42=6$。约化占据向量分别为三种 $(2,0,0)$ 的置换和三种 $(1,1,0)$ 的置换，每一种概率均为 $1/6$。这不是将原正则态约化到三模式的全二粒子张量空间并赋予九个有标签状态相同权重；约化像仍在对称子空间。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** $N=6,d=3$，由式 (20.3) 单模式均值为二，方差为
$$
 \frac{6\cdot2\cdot9}{9\cdot4}=3,
$$
不同模式间的协方差为
$$
 -\frac{6\cdot9}{9\cdot4}=-\frac32.
$$
总占据的方差是各个方差和加有序的不同坐标协方差和，即 $3\cdot3+3\cdot2\cdot(-3/2)=0$。总均值为 $3\cdot2=6$，总占据恒为六的约束与计算一致。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 全占据数的组合总数为 $D_3=\binom63=20$。第一块含二个模式且总数为 $k$，共有 $k+1$ 种方式，另一块共有 $4-k$ 种，故
$$
 \mathbb P(K_A=k)=\frac{(k+1)(4-k)}{20}.
$$
对 $k=0,1,2,3$ 依次为 $1/5,3/10,3/10,1/5$，其和为一。由对称性均值为 $3/2$，由方差公式
$$
 \operatorname{Var}K_A
 =\frac{3\cdot2\cdot2\cdot7}{16\cdot5}=\frac{21}{20}.
$$
也可直接求二阶矩为 $0+3/10+12/10+9/5=33/10$，减去均值平方 $9/4$ 正好得到 $21/20$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 此时 $q=2p+(1-p)=1+p$，$D_2=3$，$Z_2=4+2+1=7$，而原始 $p$ 在 $[0,1]$ 上密度为一。加权密度为
$$
 g(p)=\frac37(1+p)^2,\qquad 0\le p\le1.
$$
它的积分为 $(3/7)(1+1+1/3)=1$。归一化后的第一模式概率为 $|v_1|^2=2p/(1+p)$，所以约化一粒子的第一模式概率为
$$
 \int_0^1\frac{2p}{1+p}g(p)dp
 =\frac67\int_0^1(p+p^2)dp=\frac57.
$$
这与直接按三个占据权和不放回抽样的计算相同。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 令 $k=K_1$，从 $k=0$ 至3，权重依次为 $1,3,9,27$，故 $Z_3=40$。取一粒子时，第一模式概率为
$$
 \frac{0\cdot1+1\cdot3+2\cdot9+3\cdot27}{3\cdot40}=\frac{17}{20}.
$$
若保留两粒子，给定 $k$，其第一模式计数 $l$ 的概率为 $\binom{k}{l}\binom{3-k}{2-l}/3$。对 $l=0$，只有 $k=0,1$ 有贡献，合计 $(1+3/3)/40=1/20$；对 $l=1$，只有 $k=1,2$ 有贡献，合计 $(3\cdot2/3+9\cdot2/3)/40=1/5$；对 $l=2$，贡献来自 $k=2,3$，合计 $(9/3+27)/40=3/4$。其和为一，且保留两粒子的平均第一模式计数为 $1/5+2\cdot3/4=17/10$，是单粒子概率的两倍。相比之下，直接构造单粒子正则态的第一模式概率为 $3/4$，不同于 $17/20$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 若 $W'=cW$，则 $(W')^{\otimes N}=c^NW^{\otimes N}$，配分函数 $Z_N(cw)=c^NZ_N(w)$，两因子相消，$\rho_{N,W'}=\rho_{N,W}$。球面变量有 $q'=cq$，故 (21.2) 的比值 $D_N(q')^N/Z_N(cw)=D_Nq^N/Z_N(w)$ 不变；归一化向量也满足
$$
 v'(z)=\frac{\sqrt c W^{1/2} z}{\sqrt{cq(z)}}=v(z).
$$
给每个单粒子能量加常数 $\Delta E$ 时，Gibbs 权乘 $e^{-\beta\Delta E}$，所以对固定粒子数的正则态没有影响。固定总粒子数在这里很重要；若允许不同粒子数混合，平移可能改变相对权重。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 块 $A$ 的权为 $(1,2)$，其 $Z_0,Z_1,Z_2$ 分别为 $1,3,1+2+4=7$；块 $B$ 仅含权三，其配分函数为 $1,3,9$。全系统配分函数由卷积给出
$$
 Z_2(w)=1\cdot9+3\cdot3+7\cdot1=25.
$$
所以 $K_A=0,1,2$ 的概率分别为 $9/25,9/25,7/25$。这三个事件相互排斥且概率和为一，正是按模式块的粒子计数，不是不放回二粒子样本的分布。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 第二模式取 $k$ 个粒子、第一模式取 $N-k$ 个粒子时，其权恰为 $r^k$，故
$$
 Z_N=\sum_{k=0}^Nr^k=\frac{1-r^{N+1}}{1-r},\qquad
 \mathbb P(K_2=k)=\frac{(1-r)r^k}{1-r^{N+1}}\quad(0\le k\le N).
$$
当 $N\to\infty$，固定 $k$ 的概率趋于 $(1-r)r^k$。这是参数 $1-r$ 的几何律，也可看成那个几何随机变量条件于不超过 $N$ 的分布，所删去的概率尾为 $r^{N+1}$，因此总变差同样趋零。利用 $Z_N\ge1$，有
$$
 \mathbb E K_2\le\sum_{k=0}^\infty kr^k=\frac{r}{(1-r)^2}.
$$
所以从全系统随机取一个粒子时，第二模式概率为 $\mathbb E K_2/N\to0$，第一模式概率趋一。该结论针对固定两个模式和固定权比，且不是说第二模式的绝对粒子数趋零。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 三种大小二的子集对应权重 $2,3,6$，总配分函数为 $Z=11$。能级一占据的边缘概率为 $(2+3)/11=5/11$，能级二为 $(2+6)/11=8/11$，同时占据概率是 $2/11$。故
$$
 \operatorname{Cov}(X_1,X_2)
 =\frac2{11}-\frac5{11}\frac8{11}
 =-\frac{18}{121}.
$$
若删去能级一、二，只剩权重三。在 (22.5) 中 $A=e_2=0,B=e_1=3,C=e_0=1$，因此公式右侧为 $(1\cdot2)(0-9)/11^2=-18/121$，与直接计算相同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 配分生成式由 $1+az$ 变成 $(1+az)(1+bz)=1+(a+b)z+abz^2$，故 $e_0=1,e_1=a+b,e_2=ab$，其余阶为零。在有效下标零和二，平方分别为 $1$ 及 $(ab)^2$，且对应两邻阶的乘积都有一个零因子。对下标一，
$$
 (a+b)^2-e_0e_2=a^2+ab+b^2>0 .
$$
三个有效下标均严格对数凹。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 全部能级均值为 $N/m=1/2$，方差为 $1/4$，互异能级由例22.3 有协方差 $-1/12$。写成矩阵为
$$
 \Sigma=\frac13 I_4-\frac1{12}\boldsymbol 1\boldsymbol 1^{\mathsf T}.
$$
两个块的交协方差是四对不同指标协方差之和，即 $-4/12=-1/3$。每个块自身方差为 $2(1/4)+2(-1/12)=1/3$。故总数方差为 $1/3+1/3+2(-1/3)=0$，正合固定 $N=2$ 的约束。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 每条无序边权 $\gamma_{ij}$ 都是 $1/12$。差平方中，边 $(1,2)$ 为四，连接一或二与三或四的四条边各为一，边 $(3,4)$ 为零。因此 (22.6) 给
$$
 \operatorname{Var}(X_1-X_2)=\frac{4+4}{12}=\frac23 .
$$
直接核对也是 $1/4+1/4-2(-1/12)=2/3$。若误用 (22.7) 的仅对角上界，会得到 $1/2$，小于真实方差。原因是系数含相反符号，使交叉协方差项在方差展开中反而为正，不再是可丢弃的非正项。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 非平凡粒子数下，(22.6) 中每条边权 $\gamma_{ij}$ 严格正。因此对非零向量 $u$，若 $u$ 不恒定，至少一个平方差正，故 $u^{\mathsf T}\Sigma u>0$；若 $u$ 恒定，二次型为零且由行和为零有 $\Sigma u=0$。这表明核恰为全一向量张成的一维空间，故矩阵在其正交补上正定、秩为 $m-1$。若所有对数权重 $\theta_i$ 同加常数 $c$，则每个大小为 $N$ 的子集权重统一乘 $e^{cN}$，归一化后配置概率完全不变；因此这共同方向上的响应导数为零，与协方差矩阵作为 $\log Z$ Hessian 时的零方向一致。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 极端大小给 $p_0=0,p_3=1$。只取一个能级时，三个权重的和为六，最后能级的占据概率为 $p_1=3/6=1/2$。取两个能级的三种权重为 $2,3,6$，其中含最后能级的权重之和为九，故 $p_2=9/11$。于是
$$
 0=p_0<p_1=1/2<p_2=9/11<p_3=1 ,
$$
直接确认跨粒子数占据概率严格增加。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 大小零和二的正则分布分别集中于空集和全集。大小一有两个单点，概率分别为 $1/4,3/4$。取 $U\sim\operatorname{Unif}(0,1)$，若 $U<1/4$ 令 $S_1=\{1\}$，否则令 $S_1=\{2\}$；始终置 $S_0=\varnothing,S_2=\{1,2\}$。这样 $S_0\subset S_1\subset S_2$ 在每个实现中都成立，且三个时刻的大小和边缘概率均符合所需正则分布。这是定理23.2 在两能级下的直接实例。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 四个能级中选两个共有六个等概率配置，其中两个粒子都在块 $A$ 的配置有一个、都在块 $B$ 的有一个，每块各一个的有四个。因此
$$
 \mathbb P(S_A\ge1)=\mathbb P(S_B\ge1)=\frac56,
 \qquad \mathbb P(S_A\ge1,S_B\ge1)=\frac46=\frac23 .
$$
由于 $2/3=24/36<25/36=(5/6)^2$，核对了不相交块递增事件的负关联。两个指示函数不是线性占据和，故这是两两占据负协方差之外的具体结论。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 若 $g$ 对自身每个坐标均非增，则 $-g$ 非减；它仍然只依赖于块 $B$，和 $f$ 的块不相交。因此定理23.3 适用，给 $\operatorname{Cov}(f,-g)\le0$。由协方差对常倍数的线性性可得
$$
 \operatorname{Cov}(f,g)=-\operatorname{Cov}(f,-g)\ge0 .
$$
也可以在条件于第一块总数之后使用两个同向单调的条件期望，得到同样符号。注意这不意味着严格为正，如任一函数恒定时协方差就是零。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 六能级选二共有 $\binom62=15$ 个等概率配置；第一块三能级取零、一、二个的配置数分别为 $\binom30\binom32=3$、$\binom31\binom31=9$、$\binom32\binom30=3$。所以
$$
 \mathbb E e^{tS_A}=\frac{1+3e^t+e^{2t}}5.
$$
每个边缘概率为 $1/3$，(23.4) 的独立型矩生成函数上界是 $(2/3+e^t/3)^3$，适用于 $t\ge0$。例如 $e^t=2$ 时真实矩生成函数为 $11/5$，上界为 $(4/3)^3=64/27>11/5$。由 (23.5) 在 $t=\log2$ 的单次取值，得 $\mathbb P(S_A\ge2)\le2^{-2}\cdot64/27=16/27$。真实概率恰为 $3/15=1/5$；即使使用真实矩生成函数，不优化 $t$ 而仅取同一参数也只给 $11/20$ 的 Markov 上界。因此负关联提供的是可从边缘值构造的统一概率保证，而非真实尾概率的精确公式。

</div>

## 第二十四章

[返回第二十四章习题](24_fermi_block_count_real_roots_and_bernoulli_representation.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1 解。** 若 $A=\{i\}$ 且 $0<N<n$，则 $l=0,u=1,r=1$。$X$ 本身就是能级 $i$ 的占据指示变量，唯一有效硬币的成功率为
$$
  \mathbb P(i\in S)=w_i\,e_{N-1}(w_{-i})/e_N(w),
$$
其中 $w_{-i}$ 删去第 $i$ 项。$N=0$ 或 $N=n$ 时它恒为零或一，不需有效硬币。若 $A$ 是全体，则 $l=u=N$、$r=0$，计数恒是 $N$，即使具体哪些能级被占据仍可随机。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2 解。** $X=0,1,2$ 的概率分别是 $1/6,4/6,1/6$。均值为一，关于一的平方差只在两端贡献，故方差为 $1/3$。另一边两个有效参数是 $p_\pm=1/2\pm\sqrt3/6$，每个的方差为 $1/4-(\sqrt3/6)^2=1/6$。它们作为计数的独立表示，方差相加也得 $1/3$；这不是给原两占据指示变量直接相加独立方差。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3 解。** 五个等权位置中恰空一个，空位均匀。空位在块内的概率是 $2/5$，这时 $X=1$；在块外的概率 $3/5$，这时 $X=2$。所以 $P_X(z)=(2z+3z^2)/5=z(2/5+3z/5)$，固定贡献 $l=1$，另有一枚参数 $3/5$ 的有效硬币。其负根 $-2/3$ 也给 $1/(1+2/3)=3/5$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4 解。** 所有物理权都同乘 $c$ 时，任一 $N$ 元子集权同乘 $c^N$，归一化即抵消，所以多项式和根都不变。只将 $A$ 的权同乘 $c$ 时，计数 $j$ 的权变为原来的 $c^j$ 倍，新的多项式为 $P_X(cz)/P_X(c)$。若存在两个不同的可行计数且 $c\ne1$，二者的概率比变化，不能约掉；确定计数时则仍无区别。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5 解。** 实际计数满足 $Y=N-X$，所以 $\operatorname{Cov}(X,Y)=-\operatorname{Var}X<0$。若把各块的有效硬币分别构造后再让两块独立，所得两计数的协方差必为零，也会让它们的和具有正方差。这和固定总数矛盾。标量分布的分解不保证保留联合依赖。

</div>

## 第二十五章

[返回第二十五章习题](25_fermi_block_tilting_and_binomial_concentration.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** $r=2$、$\bar p=1/2$，满均匀的方差为 $2(1/2)(1/2)=1/2$。两参数到均值的平方差和为 $2(\sqrt3/6)^2=1/6$；式 (25.4) 给实际方差 $1/2-1/6=1/3$。真实块计数和同均值的二项模型都取 $0,1,2$，但后者未扣这项。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 按 $X=0,1,2$ 分别乘 $1,2,4$，由原来系数 $1,4,1$ 得 $1,8,4$。总和十三，故概率是 $1/13,8/13,4/13$。于是
$$
 \mathbb E_t X=16/13,\qquad
 \operatorname{Var}_t X=24/13-(16/13)^2=56/169.
$$
均值比原来的一大，但没有越出固定总数和块容量给出的范围。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** $e^{\Lambda(\log2)}=P_X(2)=13/6$，回换因子是 $(13/6)\,2^{-2}$。乘新概率 $4/13$ 得原概率 $1/6$。有限 $t$ 下，每枚有效硬币的参数仍严格小于一，故新均值严格小于二。只有 $t\to+\infty$ 的极限才将全部质量压到分布的上端。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** $X$ 到上端 $u=l+r$ 当且仅当 $r$ 枚有效硬币全成功，因此概率为 $\prod_i p_i$，按算术—几何均值至多 $\bar p^r$。当 $q\uparrow1$，第二项 $(1-q)\log[(1-q)/(1-\bar p)]$ 趋零，第一项趋 $\log(1/\bar p)$，所以 (25.6) 右边趋 $\exp[-r\log(1/\bar p)]=\bar p^r$。这是二项矩法在边界的读数，不一定等于实际全满概率。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 目标新成功率为 $4/5$。对数倾斜让成功与失败的概率之比乘 $e^t$；原比是 $(3/5)/(2/5)=3/2$，目标比为四。故 $e^t=8/3$、$t=\log(8/3)$。新方差就是 $(4/5)(1/5)=4/25$；前面的固定一不会贡献方差。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

在 $A$ 区，空占据概率为 $1-p$，满占据概率为 $p$；在 $B$ 区二者互换，所以约化谱相同。$V_A=p(1-p)$，$S_1=h(p)$，$S_2=-\log(p^2+(1-p)^2)$。$p=0$ 或 $1$ 时粒子完全在一侧，方差与两种熵都为零；$p=1/2$ 时方差为 $1/4$，两种熵都为 $\log2$。全局粒子数在三种情形都为一。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

两组填充基张成同一个占据子空间，故
$P=|u_1\rangle\langle u_1|+|u_2\rangle\langle u_2|$ 不变。压到 $A$ 区得
$$
 C_A=\tfrac12|a_1\rangle\langle a_1|+\tfrac34|a_2\rangle\langle a_2|.
$$
两条非零谱为 $1/2,3/4$；若另有 $A$ 轨道，谱为零。故 $V_A=1/4+3/16=7/16$，$S_1=\log2+h(3/4)$。尽管新的占据轨道在投影后未分别沿 $a_1,a_2$，谱式保持不变。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$f(v)=-\log(1-2v)$ 在 $0\le v\le1/4$ 严格凸。因此原点处切线 $2v$ 只有 $v=0$ 取等；端点割线 $4(\log2)v$ 仅在两个端点取等。$v=1/4$ 即 $\lambda=1/2$，具有最大分裂；$v=0$ 即确定空或满。由 $f(v)=2v+2v^2+O(v^3)$，$v>0$ 趋零时 $f(v)/v\to2$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

两组谱的和皆为 $2$。第一组有两个 $1/4$ 的单项方差，另两项零；第二组的每项方差为 $p(1-p)=1/8$，故总方差也为 $1/2$。第一组熵为 $2\log2$，第二组为 $4h(p)>2\log2$：因为 $p$ 严格在 $0$ 与 $1/2$ 之间，证明 (26.4) 时 $h(p)>4(\log2)p(1-p)$ 的不等号严格。两种谱都可由互相正交的跨界轨道实现。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

写 $P$ 的分块为 $\begin{pmatrix}C_A&D\\D^*&C_B\end{pmatrix}$。$P^2=P$ 的左上块给 $C_A-C_A^2=DD^*$，故 $V_A=\operatorname{tr}(DD^*)=\|D\|_{\rm HS}^2$。$S_1=0$ 当且仅当每个 $\lambda_j$ 为零或一，也即 $C_A^2=C_A$、$V_A=0$、$D=0$。这时占据投影按两个区域分块，无跨界分裂轨道；Slater 态可选成区域 Slater 态的乘积（在固定占据顺序下）。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

零温动量投影乘以 $1_{[-q_F,q_F]}$，其逆 Fourier 核在格点指标差 $i-j$ 上正是 (27.1) 的积分。若 $i=j$，积分给 $q_F/\pi$；若 $i\ne j$，由正负对称区间得到 $\sin(q_F(i-j))/(\pi(i-j))$。$I+(e^{i\theta}-1)C_L$ 的符号就是 $f_\theta(q)=1+(e^{i\theta}-1)1_{[-q_F,q_F]}(q)$。从小到大扫过 $q$，在 $-q_F$ 从 $1$ 跳到 $e^{i\theta}$，在 $q_F$ 又从 $e^{i\theta}$ 回到 $1$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$\Theta_2=\{-\pi/2,\pi/2\}$，$\Theta_3=\{-2\pi/3,0,2\pi/3\}$。令 $a=1-x,\ b=x$，三阶的三个因子相乘给
$$
 (a+b)(a+b e^{2\pi i/3})(a+b e^{-2\pi i/3})
   =(a+b)(a^2-ab+b^2)=a^3+b^3 ,
$$
其中两非实单位根之和为 $-1$、乘积为 $1$。这也是三阶熵只需要一对非零计数相位的原因，因为 $\chi_L(0)=1$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$\beta=1/4$，两个跳点的指数平方相加为 $2\beta^2=1/8$，且其距离为 $2\sin q_F$，合起来贡献 $(2L\sin q_F)^{-1/8}$。取相位 $\pm\pi/2$ 两项相乘，体积相位相消，故
$$
 S_2(L)=\frac14\log(2L\sin q_F)
               -4\log\big[G(5/4)G(3/4)\big]+o(1).
$$
这里 $S_2$ 是负对数，并非仅把单个行列式的 $1/8$ 原样当作熵系数。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

减去两条 (27.5)，同阶数的 $c_n$ 与 $\log(2L)$ 抵消，留下
$$
 S_n(L;\pi/2)-S_n(L;\pi/6)\ \longrightarrow\
       \frac{1+n^{-1}}6\log\frac{1}{1/2}
       =\frac{1+n^{-1}}6\log2 .
$$
$q_F=0$ 时占据集的测度为零，$C_L=0$，熵精确为零；两个跳点并为同一点，已不满足固定分离的 Fisher–Hartwig 渐近条件，所以不能把 $\log\sin q_F$ 在公式中直接取零参数极限。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

固定非端点的 $q_F$，第九章给 $\operatorname{Var}N_L=\pi^{-2}\log L+O(1)$；(27.5) 给 $S_2(L)=\tfrac14\log L+O(1)$。于是比值趋于 $\pi^2/4\approx2.467$，确在 $2$ 与 $4\log2\approx2.773$ 之间。方差界说明两者有相同的对数尺度，精确的系数比仍需要计数行列式的更细渐近。

</div>

## 第二十八章

[返回第二十八章](28_fermion_quasifree_relative_entropy_with_noncommuting_symbols.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

在 $Q$ 的本征基中 $X$ 的本征值为 $x_i=p_i/(1-p_i)$。迹是在所有占据图样 $S$ 上为 $\prod_{i\in S} x_i$ 求和，因此
$$
 \operatorname{Tr}\Gamma_-(X)=\prod_i(1+x_i)=\det(I+X).
$$
其中 $S=\varnothing$ 项为 $1$，不能漏掉。若再乘 $z^N$，同样的图样多一个 $z^{|S|}$，所以
$$
 \operatorname{Tr}(\rho_Q z^N)=\det(I-Q)\det(I+zX)
                             =\det(I+(z-1)Q).
$$
它在改变 $Q$ 的本征轨道而不改变本征值时不变，无法由此恢复哪个方向上有较大的占据概率。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

原第一轨道在参考态的占据为 $p=1/5$，在旋转态为 $p\cos^2\theta+q\sin^2\theta=(p+q)/2=2/5$。由于 $g(q)=\log(3/2)$、$g(p)=\log(1/4)$，(28.5) 给出
$$
 D(\rho_Q\Vert\rho_R)=\frac15\log 6.
$$
在二维旋转中，$w_{12}=w_{21}$，且两态本征值列表相同。交换两态只对调两个非对角的伯努利相对熵项，故同样等于 $\tfrac15\log6$。这不是一般相对熵有对称性的证据。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

只有中间轨道的占据会变，边界判据允许去掉其余两个确定性因子。于是
$$
 d(3/5\Vert 2/5)=\frac35\log(3/2)+\frac25\log(2/3)
                =\frac15\log(3/2).
$$
旋转后第一轨道占据为 $(3/5)\sin^2\theta>0$，但参考态在该轨道必空。旋转态在参考支撑之外有正概率，故相对熵为 $+\infty$。不管这个正占据数有多小，结论都一样。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

相加后两个自熵项 $\Phi(Q)-\Phi(R)$ 与 $\Phi(R)-\Phi(Q)$ 正好抵消，留下
$$
 \operatorname{tr}\big((Q-R)[g(Q)-g(R)]\big).
$$
这是两向之和的式子，不能推出单向相等。边界例中，全占据态对半占据态的相对熵为 $d(1\Vert1/2)=\log2$；反方向的分子态给空轨道正概率，分母态却只允许满轨道，故为 $+\infty$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

(28.2) 表明 $\log\rho_Q$ 是常数加二次量，两态的这部分期望完全相同。于是
$$
 D(\sigma\Vert\rho_Q)
 =-S(\sigma)-\operatorname{Tr}(\rho_Q\log\rho_Q)
 =S(\rho_Q)-S(\sigma).
$$
对一般密度矩阵，此处的非负性和取等也能从本征基核对：若两本征值表为 $s_i,r_j$，以本征基的平方重叠 $w_{ij}$ 加权，$D$ 是两个经典联合权表 $\{s_iw_{ij}\}$ 和 $\{r_jw_{ij}\}$ 的相对熵。二者均归一化；经典相对熵非负，取等时 $w_{ij}>0$ 的位置均有 $s_i=r_j$。和 (28.4) 后同样的本征子空间论证表明 $\sigma=\rho_Q$。所以给定二点矩时，$\rho_Q$ 是唯一最大熵态，不须额外要求候选态守粒子数。

</div>

## 第二十九章

[返回第二十九章](29_fermion_symbol_hessian_and_mutual_information_bounds.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$g(3/4)-g(1/4)=2\log3$，占据自变量的间隔为 $1/2$，所以非对角差商是 $4\log3$。$Dg_M[X]=(4\log3)X$。两个非对角平方模都是 $1$，得到 $D^2\Phi_M[X,X]=8\log3$。相对熵是去掉零次和一次项的余项，故
$$
 D(\rho_{M+tX}\Vert\rho_M)=(4\log3)t^2+O(t^4).
$$
也可只写 $o(t^2)$；四阶余项来自共轭 $\operatorname{diag}(1,-1)$ 所给的偶对称。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

在任意 $r\in(0,1)$，$d(r+t\Vert r)/t^2\to \varphi''(r)/2=1/[2r(1-r)]$。先取 $r=1/2$，足够小的正 $t$ 保持给定谱界，极限为 $2$；增大下界常数就会被这组例子否定。再取 $r=\delta$，正 $t$ 小到使 $r+t<1-\delta$，极限为 $1/[2\delta(1-\delta)]$；任何更小常数都不是统一上界。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

两本征值恰为 $1/2\pm|c|$。令 $h=-\varphi$，$h(1/2+x)=h(1/2-x)$，所以
$$
 I(A:B)=2\log2-2h(1/2+|c|)
       =4|c|^2+\frac83|c|^4+O(|c|^6).
$$
这里 $h''(1/2)=-4$、$h^{(4)}(1/2)=-32$，而奇次导数为零。由于 $\|C\|_{\mathrm F}^2=|c|^2$，比值在 $c\to0$ 时趋于 $4$，不能提高普遍下界的常数。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

记 $T=T_A\oplus T_B$。在 $\Phi(Q)-\Phi(T)-\operatorname{tr}((Q-T)g(T))$ 中加减 $\Phi(Q_0)$。$g(T)$ 分块对角，$\operatorname{tr}((Q-Q_0)g(T))=0$，故所得是 $\Phi(Q)-\Phi(Q_0)$，加上等于各块相对熵之和的 $\Phi(Q_0)-\Phi(T)-\operatorname{tr}((Q_0-T)g(T))$。第一项是互信息，所以所求恒等式成立。后两个相对熵非负，且分别只有 $T_A=P$、$T_B=R$ 才为零；最近的积态是唯一的一对真实边缘的积。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

全矩阵有本征值 $s/2,3s/2$，于是 $I=2h(s)-h(s/2)-h(3s/2)$。对固定 $a>0$，
$$
 h(as)=-as\log s-as\log a+as+O(s^2)
 \qquad(s\downarrow0).
$$
权重 $1/2+3/2=2$ 使 $\log s$ 项及线性常数项相消，留下
$$
 I=s\left(\tfrac12\log\tfrac12+\tfrac32\log\tfrac32\right)+O(s^2).
$$
括号内系数严格正，由 $a\mapsto a\log a$ 的严格凸性，或直接计算。除以 $s^2/4$ 可知比值趋于无穷。这族例子趋近谱端点，余项控制的常数不能从固定内部谱间隔的情形直接继承。

</div>

## 第三十章

[返回第三十章](30_two_dimensional_bose_box_logarithmic_capacity.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

记 $\rho(z)=-(\pi/a)\log(1-z)$，它在 $0<z<1$ 严格递增。唯一解 $\rho(z_*)=\rho$ 是 $z_*=1-e^{-a\rho/\pi}$。任取 $0<z_-<z_*<z_+<1$，由 (30.3) 在两个固定逸度的极限，充分大 $L$ 时它们的平均粒子数分别小于、大于 $N_L$。有限盒的总平均也关于 $z$ 严格递增，故 $z_L$ 被夹在其间。令 $z_\pm\to z_*$，知 $z_L\to z_*$，基态均值 $z_L/(1-z_L)\to e^{a\rho/\pi}-1$。这是一个有限常数，不按面积增长。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

对 $r=|n|^2>0$，$e^{-hr}/r=\int_h^\infty e^{-tr}\,dt$。右端非负，交换求和、积分就得所求恒等式。对 $0<h<1$，
$$
 \int_h^\infty(\Theta(t)-1)dt
 =\pi\log(1/h)+\int_h^1(\Theta(t)-1-\pi/t)dt+\int_1^\infty(\Theta(t)-1)dt.
$$
第一个剩余积分在零端可积，由 (30.4) 它的被积函数趋于 $-1$；后一积分指数收敛。在每一项上令 $h=0$ 后的和是 $\sum_{n\ne0}|n|^{-2}$，发散，不能直接得到有限结果。对数正是这串发散随低能截断位置移动的量级。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

热和分解为 $\Theta_\alpha(t)=\sum_{n_1}e^{-t n_1^2}\sum_{n_2}e^{-\alpha t n_2^2}$。分别用一维 Gaussian 的 Poisson 求和，每个一维和的首项分别是 $\sqrt{\pi/t}$、$\sqrt{\pi/(\alpha t)}$，误差的相对量级在 $t\downarrow0$ 指数小。故 $\Theta_\alpha(t)=\pi/(t\sqrt\alpha)+O(t^{-1}e^{-c/t})$，其中 $c>0$ 只依赖 $\alpha$。沿用定理 30.1 的拆法，$e^{-z}/z$ 一项积分出 $(\pi/\sqrt\alpha)\log(1/h)$，连续的 $R$ 项只给有界贡献。$\sqrt\alpha$ 是把格点 $(n_1,n_2)$ 拉到 $(n_1,\sqrt\alpha\,n_2)$ 后的基本格子面积；其倒数正是主项乘上的密度因子。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

对每个模式，$\mathbb E N_n=\sum_{j=1}^N\mathbb P(N_n\ge j)$。将 (30.7) 代入并对模式求和，左边为 $N$，乘 $Z_N$ 得递推。以 $Z_0=1$ 为起点，
$$
 Z_1=\Theta(h),\quad
 2Z_2=\Theta(h)Z_1+\Theta(2h),\quad
 \mathbb E_2 N_0=\frac{Z_1+1}{Z_2}
 =\frac{2[\Theta(h)+1]}{\Theta(h)^2+\Theta(2h)} .
$$
这里 $\Theta(h)$ 已包括零模式，不需再加一次基态；只有去掉基态的容量才用 $\Theta-1$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

在 $a_L=c\log L$ 时 $h=a_L/L^2\to0$，故
$$
 \frac{M(h)}{L^2}
 =\frac{\pi[2\log L-\log(c\log L)]+C_{\square}+o(1)}{c\log L}
 \longrightarrow \frac{2\pi}{c}.
$$
现在容量和 $N_L/L^2\to\rho$ 是同一量级，就可比较 $2\pi/c$ 与 $\rho$。这个计算只给容量尺度，不单独证明某个温标下的全分布。第 30.3 节保持 $a$ 固定，其 $M(h)/L^2$ 反而按 $\log L$ 发散；让 $a_L$ 随 $L$ 增长是在同步降温，不能沿用固定温度的极限结论。

</div>

## 第三十一章

[返回第三十一章](31_two_dimensional_bose_mesoscopic_condensate_window.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

因 $E_n$ 为均值一的指数变量，对 $j\ge0$，
$$
 \mathbb P\!\left(\left\lfloor E_n/(hr_n)\right\rfloor\ge j\right)
 =\mathbb P(E_n\ge h r_n j)=e^{-h r_n j},
$$
得到所需几何分布。比较未居中的量，$0\le E_n/r_n-hG_{n,h}<h$；均值也相差至多 $h$，故居中差的绝对值不超过 $2h$，每个固定模式在 $L^2$ 收敛。全格点有无穷多项，$2h$ 的常数上界不能求和；远端须改用独立项方差可和性，正如定理 31.1 的截断步骤。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$r_n=1$ 的格点是 $(\pm1,0),(0,\pm1)$ 四个。每个居中指数项方差为一、第三累积量为二，所以它们分别贡献 $4$ 和 $8$，均不随盒子放大而消失。四者的和是四个独立平均为一的指数和减去 $4$，矩母函数为 $e^{-4t}(1-t)^{-4}$（$t<1$）。支持下边界为 $-4$，但等于下边界的概率为零；允许该边界任意接近的是四个指数同时接近零的事件。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

累积量是对数矩母函数在 $0$ 的导数。由 (31.4)，
$$
 \kappa_j(Y)=(j-1)!\sum_{n\ne0}r_n^{-j},\qquad j\ge2 .
$$
删掉一组模式，就直接减去对应的 $(j-1)!\sum r_n^{-j}$，因为独立和的对数矩母函数相加。在二维 $j\ge2$ 已使 $\sum|n|^{-2j}$ 可和，无需再除 $\log(1/h)$；而未居中的首阶占据的近似是 $1/(hr_n)$，相应级数只有一次方，恰好出现对数阈值。由此也可见最低模式对高阶累积量影响尤其强。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

当 $x\ge0$ 时，事件 $\theta-Y\le x$ 且 $Y\le\theta$ 等价于 $\theta-x\le Y\le\theta$。由于没有端点原子，所求分布函数是
$$
 1-\frac{F_Y(\theta-x)}{F_Y(\theta)} .
$$
在 $x<0$ 时为零；在 $x=0$ 也为零，且从右连续，不存在原点原子。固定 $\theta$ 时分母正，条件下 $Y<\theta$ 几乎处处成立，所以极限的非负变量严格为正几乎处处。定理 31.2 的指数尾使它有有限的严格正均值。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

令 $\theta_h=h(N_h-M(h))$。由 $Y_h$ 紧性且 $\theta_h\to+\infty$，有 $\mathbb P(Y_h\le\theta_h)\to1$。原分布与按该事件条件化后的分布，对任何有界测试函数的期望差都趋零；而 (31.2) 给 $h[N_0-(N_h-M(h))]$ 恰等于 $-Y_h$ 的该条件分布。于是极限为 $-Y$，居中误差为 $O_{\mathbb P}(h^{-1})$。若 $N_h/M(h)\to\lambda>1$，则 $hN_h\sim\lambda\pi\log(1/h)\to\infty$，误差除以 $N_h$ 趋零，故
$$
 N_0/N_h\longrightarrow 1-\lambda^{-1}\quad\text{（依概率）}.
$$
但此时面密度 $N_h/L^2$ 按 $\log L$ 增长，违反第 30 章「固定有限面密度」的前提。

</div>

## 第32章　固定数目的玻色粒子处在几个简并基态时，大量粒子怎样分配

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$g=1$ 时 $D_n=1$ 对 $n\ge0$，故 $Z_N=\sum_{m=0}^Nq^m=(1-q^{N+1})/(1-q)$。激发占据概率 $q^m/Z_N=(1-q)q^m/(1-q^{N+1})$（$0\le m\le N$），恰是几何变量在 $G\le N$ 条件下的法。对原几何质量，事件内的条件质量总共增加 $q^{N+1}$，事件外质量总共减少同样数，故全变差为 $q^{N+1}$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

$D_{N-m}=N-m+1$，所以 $Z_N=(N+1)\sum_{m=0}^Nq^m-\sum_{m=0}^N m q^m$。第一和为 $(1-q^{N+1})/(1-q)$，第二和为 $q$ 乘第一和的导数，代入化简得 $[(N+1)-(N+2)q+q^{N+2}]/(1-q)^2$。$N=0$ 时为 $(1-2q+q^2)/(1-q)^2=1$；$N=1$ 时 $2-3q+q^3=(1-q)^2(2+q)$，故为 $2+q$，对应两个零能选择与一个激发选择。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$C=(1-1/2)^{-2}=4$，$\mathbb E_QS=2$，$g=3$ 给 $g-1=2$、$g(g-1)/2=3$。由 (32.5)，$Z_N=2N^2[1+(3-4)/N+O(N^{-2})]=2N^2[1-1/N+O(N^{-2})]$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

比例向量在紧集上有界，所以弱收敛蕴含一、二阶矩收敛。均匀单纯形矩为 $\mathbb E P_i=1/g$、$\mathbb E P_i^2=2/[g(g+1)]$、$\mathbb E P_iP_j=1/[g(g+1)]$（$i\ne j$），故极限均值 $1/g$、方差 $(g-1)/[g^2(g+1)]$、不同模式协方差 $-1/[g^2(g+1)]$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

$N-\sum K_i=|\boldsymbol M|$。定理32.1 给其一、二阶矩收敛到 $S=\sum G_j$ 的相应矩，尤其二阶矩一致有界。因此 $\mathbb E[(1-\sum K_i/N)^2]=\mathbb E|\boldsymbol M|^2/N^2\to0$。几何变量的均值 $q_j/(1-q_j)$、方差 $q_j/(1-q_j)^2$ 由几何级数求导得出；独立性使 $S$ 的两量分别为这些数之和，故依据矩收敛即得所求。

</div>

## 第33章　基态之间若只差极微小的能量，大量玻色粒子会不会放大这个差别

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

因 $\sum p_i=1$，$e^{-(\lambda+c\boldsymbol1)\cdot p}=e^{-c}e^{-\lambda\cdot p}$，故 $Z_{\lambda+c\boldsymbol1}=e^{-c}Z_\lambda$。归一化后的密度分子、分母同乘 $e^{-c}$，概率不变。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$\log Z_\lambda=\log(1-e^{-c})-\log c$，一次导数为 $1/(e^c-1)-1/c$。由 (33.5) 取负即 $\mathbb E p=1/c-1/(e^c-1)$。再求导得 $\partial_c^2\log Z_\lambda=1/c^2-e^c/(e^c-1)^2$，它就是 $\operatorname{Var}(p)$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$\lambda=0$ 时 $Z_\lambda=1,\nu_\lambda=\nu_g$，所有低模能量正好为零，故定理33.1 给定理32.4 的相同独立联合极限。由第20章的 Dirichlet 矩，$\operatorname{Var}P_i=(g-1)/[g^2(g+1)]$，不同坐标协方差 $-1/[g^2(g+1)]$，所以这些就是 Hessian 的对角、非对角元。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

$t_N=N^{-2}$ 时 $Nt_N\to0$，第一种情形，$K/N$ 趋 $[0,1]$ 均匀；$t_N=2/N$ 时 $Nt_N=2$，仍第一种，$K/N$ 趋密度 $2e^{-2x}/(1-e^{-2})$ 的分布。$t_N=N^{-1/2}$ 属第二种，$t_NK=K/\sqrt N$ 趋标准指数法而比例趋零；$t_N=1$ 属第三种，原占据数 $K$ 本身趋参数 $1-e^{-1}$ 的几何法。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

先取未截断几何变量 $G$。若 $G\le N$，令 $K=G$；若 $G>N$，独立另抽一个条件于不超过 $N$ 的几何变量并赋给 $K$。在第一个事件内，$G$ 的条件法已经是所需截断法，两个分支都给该法，故 $K$ 的边际正确。两者不相等恰在 $G>N$，失败概率为 $e^{-(N+1)t_N}$。在第二种尺度该概率趋零，任何确定缩放后成功事件内两变量仍相等，故对有界测试函数的期望差至多其上界乘两倍失败概率而趋零，与未截断变量的弱极限相同。

</div>


## 第34章　等能模式的数量也随粒子数增长时，一个模式还能占据宏观数目的粒子吗

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

这里 $r=2,s=1$，剩下的两个模式分两个粒子，有 $\binom{3}{1}=3$ 种；总分割数为 $\binom63=20$，故概率 $3/20$。用 (34.4)，比值为
$(g-1)_{\underline 2}(N)_{\underline1}/(N+g-1)_{\underline3}
 =3\cdot2\cdot3/(6\cdot5\cdot4)=3/20$，两种计算一致。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

$\gamma=2$，$q=1/(1+2)=1/3$。固定二维极限为独立几何变量，所求联合概率趋 $(1-q)^2q^{2+1}=(2/3)^2(1/3)^3=4/243$。单个模式均值 $N/g_N=1/2$（精确），由 (34.6) 方差极限为 $(1+\gamma)/\gamma^2=3/4$，也就是几何分布的 $q/(1-q)^2$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

单个模式插入生成因子 $2z^2/(1-z)^3$，其余 $g-1$ 模式因子为 $(1-z)^{-(g-1)}$，乘积为 $2z^2/(1-z)^{g+2}$。$z^N$ 系数为 $2\binom{N+g-1}{g+1}$（$N=1$ 时为零），除以总分割数 $\binom{N+g-1}{g-1}$ 得 $2N(N-1)/(g(g+1))$。再由交换性和 (34.6)，
$$
 \operatorname{Var}\left(\sum_iK_i\right)
 =g\operatorname{Var}(K_1)+g(g-1)\operatorname{Cov}(K_1,K_2)=0
$$
因为两项大小完全相同、符号相反，与固定总粒子数严格相容。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

经验空模式比例是 $\widehat p_N(0)$。其均值由一维几何极限趋 $1-q=\gamma/(1+\gamma)$。其方差为单个指示方差除以 $g_N$，加上 $(g_N-1)/g_N$ 倍的两个不同指示协方差。第一项趋零；定理34.1 已证明二维极限独立，故后一协方差也趋零。因此经验比例依均方、从而依概率趋所述常数。有限系统中指示变量并不独立，但交换性和有限维的极限结论已经足够。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

按模式等概率抽样时，占据至少 $m$ 的经验比例是 $\sum_{k\ge m}\widehat p_N(k)$。全变差界直接保证它趋 $\sum_{k\ge m}(1-q)q^k=q^m$ 依概率。若在原样本的 $N$ 个粒子中等概率抽取一个，给定占据向量，所在模式占据为 $k$ 的概率是 $k\,\#\{i:K_i=k\}/N=(g_N/N) k\widehat p_N(k)$，即按粒子数加权而非按模式均匀抽样。对固定 $k$，这个量趋 $\gamma k(1-q)q^k$（$k=0$ 时为零），它也是归一化概率质量，因为 $\gamma\sum k(1-q)q^k=\gamma q/(1-q)=1$。

</div>

## 第35章　从数量越来越多的等能模式中寻找占据最多的那个，它到底会有多大

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$N+g-1=7$。由 (35.1)，$\Pr(K_1\ge2)=(5\cdot4)/(7\cdot6)=10/21$。两模式都至少占据2个粒子，需要先减去4个，故联合概率
$A_N(4)=(5\cdot4\cdot3\cdot2)/(7\cdot6\cdot5\cdot4)=1/7$。比较 $1/7=63/441<(10/21)^2=100/441$，与 (35.2) 的负相关界相符。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$\gamma=3$，所以 $q=1/4$。定理35.2 给 $M_N/\log g_N\to1/\log4$ 依概率，且 $\mathbb EM_N\sim\log g_N/\log4$。因 $g_N/N\to3$，$\log g_N/N\to0$，所以 $M_N/N\to0$ 依概率。这是对所有模式最大值的结论，比一个固定编号模式的比例趋零强。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

随机变量 $\binom{X_N(d)}j$ 等于相互不同的 $j$ 个模式组成的无序子集之数，条件是该子集内所有模式都达到阈值。将它写成对全部 $\binom gj$ 个子集的指示变量之和，取期望后由交换性及 (35.1) 得 $\binom gj A_N(jd)$。若 $g_Nq_N^{d_N}\to2$，定理35.3 给 $\operatorname{Poisson}(2)$ 极限。因此没有超限模式的概率趋 $e^{-2}$，恰有两个的概率趋 $e^{-2}2^2/2!=2e^{-2}$。后者可由整数分布的弱收敛，在 $2\pm1/2$ 的两个连续点相减得到。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

每个超限指标的均值为 $p=A_N(d_N)$、方差 $p(1-p)$。两个不同指标的协方差 $A_N(2d_N)-p^2\le0$，所以总数方差至多 $gp=\mathbb E X_N(d_N)$。因 $d_N=O(\log g_N)$，(35.3) 给 $A_N(d_N)=q_N^{d_N}(1+o(1))$；又 $d_N\le(1-\epsilon)b_N$，故 $\mathbb E X_N\ge g_N^{\epsilon}(1+o(1))$。因此
$$
 \Pr(M_N<d_N)=\Pr(X_N(d_N)=0)
   \le\frac{\operatorname{Var}(X_N)}{(\mathbb E X_N)^2}
   \le\frac1{\mathbb EX_N}=O(g_N^{-\epsilon})\to0 .
$$
这个推导没有假定所有超限指标独立。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

若 $g_N=N$，则 $\log(1/q_N)=\log(2-1/N)=\log2+O(1/N)$，且严格小于 $\log2$。所以
$$
 b_N-\log_2N=O((\log N)/N)\to0
$$
且为正。在 $N=2^k$ 时，$b_N=k+o(1)$ 且略大于 $k$，小数部分趋零；(35.10) 在 $y=0,q=1/2$ 给概率极限 $\exp(-1/2)$。而 $N=3\cdot2^{k-1}$ 时 $\log_2N=k+\log_2(3/2)$，小数部分趋 $\eta=\log_2(3/2)\in(0,1)$，故 $q^{1-\eta}=2^{\eta-1}=3/4$，概率极限为 $\exp(-3/4)$。两种极限不同，反映整数阈值的格点效应；不是 (35.5) 的首阶尺度错误。

</div>


## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

独立几何向量的概率为
$$
 \prod_i(1-q_i)q_i^{k_i}
 =\prod_i(1-q_i)z^{\sum_i k_i}e^{-\beta_g\sum_iE_{i,g}k_i}.
$$
条件于 $\sum_i k_i=N_g$ 时，前两个因子为公共常数，与 (36.1) 正则概率成比例，所以 (36.2) 成立。合法 $z$ 从零增加到上端，各 $q_i/(1-q_i)$ 连续严格递增，左端从零增至无穷（至少一个能量最小模式使分母趋零），故配平有唯一解。若所有能量相同，则共同参数满足 $gq/(1-q)=N_g$，给 $q=N_g/(N_g+g)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

由几何级数，
$$
 \mathbb E e^{itX}=\sum_{k\ge0}(1-q)(qe^{it})^k=\frac{1-q}{1-qe^{it}},
$$
模平方为 $(1-q)^2/[(1-q)^2+4q\sin^2(t/2)]=[1+4q(1-q)^{-2}\sin^2(t/2)]^{-1}$。当 $q_->0$，单个方差 $v=q/(1-q)^2$ 一致有正下界，因而 $m$ 个变量的总方差与 $m$ 同阶，且每个因子远离原点频率时产生统一衰减。如果参数可以趋零，需要用实际总方差及其他条件重新控制这种统一界，不能直接套用这里的按模式数形式。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

两类几何均值分别为 $1/2,2$，每模式平均为 $\tfrac12(1/2+2)=5/4$，故 $N_g=5g/4$ 在四的倍数规模下为整数。两类空模式概率分别为 $2/3,1/3$，由定理36.3，极限经验空模式比例是 $\tfrac12(2/3+1/3)=1/2$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

两模式的极限乘积几何法给同时为空的概率 $(2/3)(1/3)=2/9$。和为一的可能有两个，由独立乘积得到
$$
 \Pr(X_1=1,X_2=0)+\Pr(X_1=0,X_2=1)
 =\frac{2}{9}\cdot\frac13+\frac23\cdot\frac29=\frac29.
$$
定理36.2 的全变差等价保证这些事件在正则法下的概率也趋于所求值。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

由 $d=2$ 的全变差等价，两个指定模式占据分别为 $k,l$ 的联合概率与未条件化乘积的对应概率之差一致为 $o(1)$。由 $d=1$ 的同样结论，两个边缘概率分别与各未条件化概率之差均为 $o(1)$。把联合概率减去边缘概率乘积，得到不同模式的指示变量协方差一致为 $o(1)$。不过经验比例方差乘 $g$ 时，非对角协方差共有 $g(g-1)$ 项并乘 $1/g$；单个协方差仅知道趋零，仍可能是 $1/g$ 阶且总贡献为常数。因此不能由有限模式等价推出完整涨落方差，必须保留总粒子数约束。

</div>

## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

未条件化的两个归一化统计 $A_g,B_g$ 的协方差矩阵半正定，所以对任何 $\lambda\in\mathbb R$，
$\operatorname{Var}(A_g-\lambda B_g)\ge0$。取极限得到 $a-2b\lambda+c\lambda^2\ge0$。令 $\lambda=b/c$（$c>0$），得 $a-b^2/c\ge0$。该 $\lambda$ 恰为将 $A_g$ 的极限协方差方向投影到 $B_g$ 方向时的最优线性系数，因此残差平方尺度是这一方差。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

令 $p_l=(1-q)q^l$，则 $f$ 是 Bernoulli 指示，均值 $p_l$、方差 $p_l(1-p_l)$。又 $f(X)X=l f(X)$，故协方差为 $lp_l-p_l q/(1-q)=p_l(l-q/(1-q))$。取 $l=0$，得到 $a=q(1-q)$、$b=-q$、$c=q/(1-q)^2$，条件方差即 $q(1-q)-q^2(1-q)^2/q=q^2(1-q)$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

两类各占一半，因此
$$
 a=\tfrac12((1/3)(2/3)+(2/3)(1/3))=2/9,\quad b=-1/2,\quad
 c=\tfrac12((1/3)/(2/3)^2+(2/3)/(1/3)^2)=27/8 .
$$
故正则方差为 $2/9-(1/4)/(27/8)=2/9-2/27=4/27$，比独立模型的 $2/9=6/27$ 少 $2/27$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$q=1/2$ 时 $p_0=1/2,p_1=1/4$。两个事件互斥，未条件化的指示协方差为 $-p_0p_1=-1/8$，所以
$$
 \Sigma=\begin{pmatrix}1/4&-1/8\\-1/8&3/16\end{pmatrix}.
$$
几何均值为一、方差 $c=2$，与占据数协方差列向量为
$\mathbf b=(-1/2,0)^{\mathsf T}$，因为 $p_1(1-\mathbb E X)=0$。扣除 $\mathbf b\mathbf b^{\mathsf T}/2$ 后，条件极限协方差为
$$
 \begin{pmatrix}1/8&-1/8\\-1/8&3/16\end{pmatrix}.
$$
其行列式 $3/128-1/64=1/128>0$，对角也正，确实正定。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

均匀总和分割数为 $\binom{N+g-1}{g-1}$，设 $N=N_g$。固定一或两模式为空分别使分割的模式数减少一或二，故令 $p_0=\mathbb P(K_1=0)$、$p_{00}=\mathbb P(K_1=K_2=0)$，当 $g\ge3$，
$$
 p_0=\frac{g-1}{N+g-1},\qquad
 p_{00}=\frac{(g-1)(g-2)}{(N+g-1)(N+g-2)}.
$$
直接相减，
$$
 p_{00}-p_0^2=-\frac{N(g-1)}{(N+g-1)^2(N+g-2)}.
$$
于是
$$
 g\,\operatorname{Var}(\widehat\pi_g(0))
 =p_0(1-p_0)+(g-1)(p_{00}-p_0^2).
$$
因 $N/(N+g)\to q$ 与 $g/(N+g)\to1-q$，第一项趋于 $q(1-q)$，第二项趋于 $-q(1-q)^2$。相加得到 $q^2(1-q)$，恰与 (37.6) 的极限 Gaussian 方差一致。这是通过精确组合方差独立验证该系数，而不仅由弱分布收敛推断二阶矩收敛。

</div>
