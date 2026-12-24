# 第十八章　独立子系统的熵衰减为什么可以保留最慢速率

上一章定义了可逆链的修正对数 Sobolev 常数，它恰等于对任意初态成立的相对熵指数衰减的最佳常数。但要真的求出这个常数，通常需要比较不同概率密度，而不仅仅计算生成元的特征值。本章先对一个完全对称的双状态链完成全密度上的精确计算；再对任意有限多个彼此独立的可逆链证明张量化，即整体的最佳熵速率恰是各子系统中的最小值。由此可看出在乘积系统维数增大时，一个保守谱隙比较中的小平衡概率并不必然决定真实的衰减率。

## 18.1 对称双状态链的最佳熵速率

设状态为 $\{0,1\}$，双向速率皆为 $a>0$，平衡分布为 $\pi=(1/2,1/2)$。归一且严格正的密度都有形式 $f=(1+u,1-u)$，其中 $-1<u<1$。取上一章熵与 Dirichlet 形式的规范。

**定理 18.1（双状态精确常数）。** 此链的修正对数 Sobolev 常数为 $\alpha_*=4a$。对任意概率密度，
$$
 H(P_tf)\le e^{-4at}H(f),
 \tag{18.1}
$$
且不能用更大的指数常数统一替换 $4a$。

**证明。** 直接代入得
$$
 H(f)=\tfrac12[(1+u)\log(1+u)+(1-u)\log(1-u)],
 \qquad
 \mathcal E(f,\log f)=a u\log\frac{1+u}{1-u}.
$$
第一项作为 $u$ 的函数，其在零处为零，导数为 $\frac12\log((1+u)/(1-u))$。利用 $|u|<1$ 上几何级数的积分可展开成 $\log((1+u)/(1-u))=2\sum_{k\ge1}u^{2k-1}/(2k-1)$（在任意严格小于一的闭区间一致收敛）。于是
$$
 H(f)=\sum_{k\ge1}\frac{u^{2k}}{2k(2k-1)},\qquad
 \mathcal E(f,\log f)=2a\sum_{k\ge1}\frac{u^{2k}}{2k-1}.
$$
对每个 $k\ge1$，右式第 $k$ 项等于左式对应项的 $4ak$ 倍，而 $u^{2k}\ge0$。故对所有 $|u|<1$ 都有 $\mathcal E(f,\log f)\ge4aH(f)$。当 $u\to0$ 且 $u\ne0$，两式的低阶项为 $u^2/2$ 与 $2a u^2$，比值恰趋于 $4a$；因此最优下确界为 $4a$。最后由定理 17.2 得统一指数界，并已说明它不可能再提高。若初始密度恰有一个坐标为零，耗散形式在零时可能发散，但正时间后密度严格正，且第十七章的连续延拓同样给 (18.1)。

该链的 $-L$ 特征值为零与 $2a$，因此精确常数 $4a=2\lambda$，达到了 (17.4) 的上界。以下证明当多个这样的子系统独立运行时，此精确结果不会随维数而退化。

## 18.2　熵分解所需的凸性也适用于非归一局部密度

为处理乘积系统的局部坐标函数，对任意有限严格正概率分布 $\pi$ 及正函数 $f$（不必归一），定义齐次熵
$$
 \operatorname{Ent}_\pi(f)=\sum_x\pi(x) f(x)\log f(x)
                     -\langle f,1\rangle_\pi\log\langle f,1\rangle_\pi.
$$
它在归一密度时恰等于 $H(f)$。两边同时乘正数 $c$ 时，$\operatorname{Ent}_\pi(cf)=c\operatorname{Ent}_\pi(f)$，且 $\mathcal E(cf,\log(cf))=c\mathcal E(f,\log f)$（常数 $\log c$ 在差值中消失）。所以单个链的最优不等式对所有正函数亦成立：
$$
 \mathcal E(f,\log f)\ge\alpha_*\operatorname{Ent}_\pi(f).
 \tag{18.2}
$$

**引理 18.2（齐次熵的凸性）。** $\operatorname{Ent}_\pi$ 是正函数组成的凸集上的凸泛函。

**证明。** 令 $f_s=f+sg$ 是一条完全位于正函数集内的线段，$g$ 为任意实函数。作有限求和微分两次得到
$$
 \frac{d^2}{ds^2}\operatorname{Ent}_\pi(f_s)
  =\sum_x\pi(x)\frac{g(x)^2}{f_s(x)}
       -\frac{(\sum_x\pi(x)g(x))^2}{\sum_x\pi(x)f_s(x)}.
$$
Cauchy–Schwarz 对 $\sqrt{f_s(x)}$ 和 $g(x)/\sqrt{f_s(x)}$（以 $\pi(x)$ 加权）给第二项不超过第一项。因此每条线段上的二阶导非负，证明凸性。不必要求各被混合函数有相同的均值。

## 18.3　把联合熵控制为各坐标条件熵之和

取有限严格正概率分布 $\pi_1,\ldots,\pi_m$，积测度记为 $\Pi=\bigotimes_i\pi_i$，点写成 $x=(x_1,\ldots,x_m)$。对其中函数 $f>0$ 而言，固定除了第 $i$ 个分量以外的所有坐标 $x_{\ne i}$，将其视为单变量正函数，再作齐次熵，记为 $\operatorname{Ent}_{\pi_i}(f(\cdot,x_{\ne i}))$。

**定理 18.3（条件熵的张量化上界）。** 有
$$
 \operatorname{Ent}_\Pi(f)
 \le\sum_{i=1}^m
     \mathbb E_{\Pi_{\ne i}}
       \operatorname{Ent}_{\pi_i}(f(\cdot,X_{\ne i})).
 \tag{18.3}
$$
其中 $\Pi_{\ne i}$ 是其余坐标的积测度，$\mathbb E$ 只对这些坐标平均。

**证明。** 先取两个因子，记 $\pi_1=\pi,\pi_2=\rho$。设 $F(y)=\mathbb E_\pi[f(X,y)]$。直接展开齐次熵的定义得到精确分解
$$
 \operatorname{Ent}_{\pi\otimes\rho}(f)
 =\mathbb E_\rho\operatorname{Ent}_\pi(f(\cdot,Y))
            +\operatorname{Ent}_\rho(F).
 \tag{18.4}
$$
第一项展开为 $\mathbb E f\log f-\mathbb E_\rho F\log F$，后项恰补上 $\mathbb E_\rho F\log F-(\mathbb E_\rho F)\log(\mathbb E_\rho F)$，故等式成立。由于 $F$ 是函数 $f(x,\cdot)$ 关于权 $\pi(x)$ 的凸组合，引理 18.2 给 $\operatorname{Ent}_\rho(F)\le\mathbb E_\pi\operatorname{Ent}_\rho(f(X,\cdot))$。代回得到两个因子的 (18.3)。

对一般 $m$，把前 $m-1$ 个因子视为单个积测度 $\pi'$，最后一个因子视为 $\rho$。应用两因子上界，它的首项是在给定最后坐标下的前 $m-1$ 因子熵，按归纳假设控制为这若干坐标的条件熵之和；最后再按照 $\rho$ 平均，恰得 (18.3) 的前 $m-1$ 项。其余项就是最后坐标的条件熵。$m=1$ 时为等号，归纳结束。

请注意 (18.3) 一般不是等式；两个随机变量的联合相对熵既含边缘的不平衡，也含依赖性。条件熵上界允许这些依赖性存在，并没有在处理中把联合密度假设成积密度。

## 18.4 独立生成元的和具有精确的最小常数

对第 $i$ 个坐标的不可约可逆链记生成元 $L_i$、Dirichlet 形式 $\mathcal E_i$、最优常数 $\alpha_i$。在整体函数 $f$ 上令 $L_i^{[i]}$ 只作用于第 $i$ 个坐标，其他坐标固定。定义乘积链生成元
$$
 \mathcal L=\sum_{i=1}^m L_i^{[i]}.
$$
每个坐标独立运行，避免将该定义误写为一次跳跃中所有坐标同时更新的转移矩阵乘积。由于各因子链分别可逆，其他坐标的平衡权相乘后仍保持详细平衡；乘积链也不可约（逐坐标使用正率路径即可）。所以第十七章的结论在整体链及 $\Pi$ 上适用。

**定理 18.4（最优修正常数的张量化）。** 对上述乘积生成元，整体最优修正对数 Sobolev 常数为
$$
 \alpha_{\mathrm{prod}}=\min_{1\le i\le m}\alpha_i.
 \tag{18.5}
$$
因此任意联合初始密度，包括坐标相关的密度，都有
$$
 H_\Pi(e^{t\mathcal L}f)
 \le e^{-t\min_i\alpha_i} H_\Pi(f).
 \tag{18.6}
$$

**证明。** 由于 $\mathcal L$ 为坐标生成元的和，其 Dirichlet 形式满足
$$
 \mathcal E_{\mathrm{prod}}(f,\log f)=
  \sum_{i=1}^m\mathbb E_{\Pi_{\ne i}}
     \mathcal E_i(f(\cdot,X_{\ne i}),\log f(\cdot,X_{\ne i})).
$$
这是由 $-\langle f,\mathcal L\log f\rangle_\Pi$ 逐项拆和并固定其他坐标得到的。令 $\alpha_{\min}=\min_i\alpha_i$。由齐次不等式 (18.2)，右边每一项都至少为 $\alpha_i$ 乘以相应的条件熵；因为条件熵非负，故又不小于 $\alpha_{\min}$ 乘以条件熵。求和再用 (18.3) 得
$$
 \mathcal E_{\mathrm{prod}}(f,\log f)\ge
      \alpha_{\min}\operatorname{Ent}_\Pi(f).
$$
对归一正密度，这给 $\alpha_{\mathrm{prod}}\ge\alpha_{\min}$。反过来只看依赖某一坐标 $i$ 的函数 $f(x)=g(x_i)$。若 $g$ 是正归一 $\pi_i$ 密度，则 $f$ 对 $\Pi$ 也归一，整体的熵和耗散分别恰为该坐标的原熵、原耗散（其他坐标生成元作用为零）。所以整体比值的下确界 $\alpha_{\mathrm{prod}}$ 不超过该坐标中所有这类比值的下确界 $\alpha_i$，对每一个 $i$ 都成立，即不超过 $\alpha_{\min}$。两向证明给 (18.5)，再由定理 17.2 得 (18.6)。证明完全没有要求初始联合密度为坐标积形式。

特别地，在 $m$ 个独立对称双状态链（跳率分别为 $a_i$）的布尔立方体上，整个系统的最优熵衰减率恰为 $4\min_i a_i$，与状态数 $2^m$ 没有直接的指数衰减关系。相比之下，(17.4) 中的最小平衡概率在这例中是 $2^{-m}$，说明那一粗略通用下界并不应被当成实际最优常数。

## 习题

<div data-mb-exercise="ch18-ex01">

对称二状态链两边速率为三。从给定初始概率密度 $f=(1.6,0.4)$ 出发，写出 $f_t$ 及精确熵表达式，并求最优统一熵指数速率。

</div>

<div data-mb-exercise="ch18-ex02">

取两个对称二状态链，速率分别为一、二。证明乘积链的最优修正常数为四，给出一列整体的正密度使耗散比趋于这个数。

</div>

<div data-mb-exercise="ch18-ex03">

对两个均匀二状态因子，取联合密度 $f(x,y)=1+\varepsilon(-1)^{x+y}$，其中 $|\varepsilon|<1$。计算联合熵与两个条件熵的平均，指出 (18.3) 是否严格，以及边缘密度的熵是否含有全部联合熵。

</div>

<div data-mb-exercise="ch18-ex04">

证明当 $f(x_1,\ldots,x_m)=\prod_i g_i(x_i)$，各 $g_i$ 为正归一密度时，(18.3) 取等。并证明在这样的密度上，整体耗散正好为各坐标耗散之和。

</div>

<div data-mb-exercise="ch18-ex05">

考虑所有坐标边跳率同为 $a$ 的 $m$ 维布尔立方体链。用乘积的特征函数求谱隙，并同时给出 (17.4) 的粗略 $\alpha_*$ 下界和本章的精确常数。比较其随维数的行为。

</div>
