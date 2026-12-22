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
