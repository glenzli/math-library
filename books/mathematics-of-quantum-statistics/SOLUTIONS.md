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
