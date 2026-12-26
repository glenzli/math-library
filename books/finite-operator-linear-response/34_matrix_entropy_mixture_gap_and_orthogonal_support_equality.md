# 第三十四章　有限矩阵状态的混合熵增加多少，何时完整保留了混合标签的熵

第三十一、三十二章建立矩阵相对熵的联合凸性、支撑约定及单调性，第三十三章给有限维熵的连续性估计。本章回到一个基本的有限矩阵问题：已知若干密度矩阵及其混合权重，混合态的熵与各分量熵的加权平均之间相差多少？这个差既非负，又不超过混合权重本身的概率熵。本章证明两端的不等式及准确取等条件，即下端要求所有分量相同，上端要求分量的支撑两两正交；全程允许密度矩阵秩亏。

## 34.1　混合矩阵与支撑关系

设 $\rho_1,\ldots,\rho_m$ 是同一 $d$ 维复 Hilbert 空间上的密度矩阵（半正定、迹一），$p_i>0$ 且 $\sum_i p_i=1$；零权重项可丢弃。定义
$$
 \bar\rho=\sum_i p_i\rho_i,\qquad
 S(\rho)=-\operatorname{tr}\rho\log\rho,\qquad
 H(p)=-\sum_i p_i\log p_i .
$$
自然对数及 $0\log0=0$ 的约定与前文章节相同。

若 $v\in\ker\bar\rho$，则
$$
 0=\langle v,\bar\rho v\rangle
   =\sum_i p_i\|\rho_i^{1/2}v\|^2.
$$
各项非负、权重正，所以 $v\in\ker\rho_i$ 对每个 $i$ 成立。反过来全部核中的向量显然属于 $\ker\bar\rho$。因此
$$
 \ker\bar\rho=\bigcap_i\ker\rho_i,\qquad
 \operatorname{supp}\rho_i\subseteq\operatorname{supp}\bar\rho .
 \tag{34.1}
$$
每个相对熵 $D(\rho_i\Vert\bar\rho)$ 均有限（第三十二章的支撑约定）。定义混合熵缺口
$$
 \chi=S(\bar\rho)-\sum_i p_iS(\rho_i).
 \tag{34.2}
$$
这是有限矩阵熵的组合量，也常称此有限状态集合的 Holevo 量。

**命题 34.1（混合熵的相对熵恒等式）。**
$$
 \chi=\sum_i p_iD(\rho_i\Vert\bar\rho)\ge0.
 \tag{34.3}
$$
并且 $\chi=0$ 当且仅当所有正权重的 $\rho_i$ 相同。

**证明。** 按 (34.1)，可以在 $\bar\rho$ 的支撑上取其对数，再在核上任意延拓为零，所有相关迹表达一致。于是
$$
 \begin{aligned}
 \sum_i p_i D(\rho_i\Vert\bar\rho)
 &=\sum_i p_i\operatorname{tr}\rho_i\log\rho_i
       -\operatorname{tr}\bar\rho\log\bar\rho\\
 &=S(\bar\rho)-\sum_i p_i S(\rho_i).
 \end{aligned}
$$
由第三十二章的矩阵 Pinsker 不等式，每项相对熵非负，且若为零则迹距离为零，即 $\rho_i=\bar\rho$。因所有权重严格正，总和取零时每项均零，得到各分量相同。反过来同一矩阵的混合熵缺口显然零。证毕。

这不仅得到 von Neumann 熵的凹性，也给其在密度矩阵集合上的严格取等判据。不需要选择共同本征基，因为 (34.3) 是由迹的线性性直接展开的。

## 34.2　矩阵序给每个分量的相对熵上界

对每个 $i$，显然 $\bar\rho\succeq p_i\rho_i$。严格正定时，上一章关于矩阵对数的单调性可由逆矩阵的反向序和积分公式得出 $\log\bar\rho\succeq\log(p_i\rho_i)$。但当分量秩亏时，两者对数可能在核方向未定义，不能无条件在全空间直接相减。以下用 resolvent 积分在所需的迹上处理支撑边界，同时保留取等条件。

**引理 34.2（支撑上的对数序及等号）。** 设 $R$ 是密度矩阵，$a>0$，$B\succeq aR$。这里 $B$ 半正定，不必迹一。则
$$
 \operatorname{tr}R\log B-\operatorname{tr}R\log(aR)\ge0,
 \tag{34.4}
$$
而且等号当且仅当
$$
 (B-aR)R=0 .
 \tag{34.5}
$$
对数迹均按第三十二章的支撑约定合法。

**证明。** 记 $A=aR$、$C=B-A\succeq0$。由 $A\preceq B$、$a>0$，$\operatorname{supp}R=\operatorname{supp}A\subseteq\operatorname{supp}B$。对每个 $t>0$，逆矩阵的反向序给
$$
 K_t=(A+tI)^{-1}-(B+tI)^{-1}\succeq0.
$$
利用标量恒等式
$$
 \log b-\log a_0=\int_0^\infty
                   [(a_0+t)^{-1}-(b+t)^{-1}]dt
 \quad(a_0,b>0),
$$
对 $A,B$ 的谱分别计算，再乘 $R$ 取迹，得到
$$
 \operatorname{tr}R[\log B-\log A]
                    =\int_0^\infty\operatorname{tr}(R K_t)\,dt .
 \tag{34.6}
$$
为避免对奇异对数作未经定义的操作，可理解其左侧为两个分别合法的迹的差：$R$ 对两矩阵的零本征空间没有分量，而谱分解只涉及其正本征值的有限项。对每个正本征值 $a_0$，$\log a_0=\int_0^\infty[(1+t)^{-1}-(a_0+t)^{-1}]dt$，两组谱权之和均为 $\operatorname{tr}R=1$，所以公共项抵消，给 (34.6)。这些有限加权积分在零端由严格正的参与本征值保证无发散，在无穷远的单项差为 $O(t^{-2})$。

因 $R,K_t$ 均半正定，$\operatorname{tr}(R K_t)\ge0$，故 (34.4) 成立。如果等号成立，连续非负函数 $t\mapsto\operatorname{tr}(R K_t)$ 在 $(0,\infty)$ 的积分为零，必处处为零。又
$\operatorname{tr}(R K_t)=\|K_t^{1/2}R^{1/2}\|_{\mathrm F}^2$，
故 $K_t$ 消去 $\operatorname{supp}R$。对其任意向量 $v$，
$$
 (B+tI)^{-1}v=(A+tI)^{-1}v.
$$
令 $w=(A+tI)^{-1}v$，因 $A=aR$，逆算子保持且可逆于 $\operatorname{supp}R$，因此 $w$ 可遍历该支撑。两边分别用 $A+tI$ 与 $B+tI$ 乘回 $w$，得到 $(B-A)w=0$ 对整个 $\operatorname{supp}R$ 成立，即 (34.5)。

反向若 $(B-A)R=0$，由于 $R$ 在其支撑上严格正，$B-A$ 消去该支撑；又 $A$ 自伴且保持该子空间，$B$ 在该子空间上和 $A$ 一样作用，其正对数亦相同。所以两个迹相等。证毕。

这里的等号分析不仅给出某个数值界，还明确指出：要保持由矩阵序产生的对数上界取等，额外的正矩阵必须完全不作用于指定分量的支撑。

## 34.3　混合熵缺口的完整两端及取等

**定理 34.3（熵的混合上下界）。** 对任意上述有限状态混合，
$$
 \sum_i p_iS(\rho_i)
   \le S(\bar\rho)
   \le H(p)+\sum_i p_i S(\rho_i) .
 \tag{34.7}
$$
等价地 $0\le\chi\le H(p)$。左不等式取等当且仅当所有正权分量相同；右不等式取等当且仅当不同正权分量的支撑空间两两正交。

**证明。** 下界及等号已在命题34.1证明。上界对每个 $i$ 使用引理34.2，取 $R=\rho_i,a=p_i,B=\bar\rho$。由于在 $\operatorname{supp}\rho_i$ 上有 $\log(p_i\rho_i)=(\log p_i)I+\log\rho_i$，(34.4) 等价于
$$
 D(\rho_i\Vert\bar\rho)
 \le \operatorname{tr}\rho_i\log\rho_i
          -\operatorname{tr}\rho_i\log(p_i\rho_i)
 =-\log p_i .
$$
乘权 $p_i$ 后求和，结合 (34.3) 即得 $\chi\le H(p)$。

若总上界取等，每项的非负差都必须零，故引理34.2对每个 $i$ 给
$(\bar\rho-p_i\rho_i)\rho_i=0$，即 $\sum_{j\ne i}p_j\rho_j$ 消去 $\operatorname{supp}\rho_i$。对任意 $v$ 属于该支撑，展开二次型
$\sum_{j\ne i}p_j\|\rho_j^{1/2}v\|^2=0$，
所有权重正，因此 $\rho_jv=0$ 对 $j\ne i$ 成立。这恰表示不同支撑正交。

反过来，若各支撑两两正交，则 $\bar\rho-p_i\rho_i$ 消去 $\rho_i$ 的支撑，故由引理等号部分，每个 $D(\rho_i\Vert\bar\rho)=-\log p_i$，求和即得上界取等。证毕。

这一上界同时包含概率混合与量子矩阵自身的不确定性。例如所有分量均为纯态时，每个 $S(\rho_i)=0$，混合熵位于 $[0,H(p)]$；上界只有在纯态向量两两相互正交时达到。对于秩亏的混合分量，其支撑可以是维数大于一的子空间；上界不要求分量自身熵为零，只要求支撑相互不重叠。

## 34.4　块标签矩阵核对与条件熵

将概率标签装入 $m$ 维 Hilbert 空间，正交基为 $|i\rangle$，构造块对角密度矩阵
$$
 \Omega_{XQ}=\sum_i p_i |i\rangle\langle i|\otimes\rho_i,\qquad
 \Omega_X=\operatorname{diag}(p_1,\ldots,p_m),
 \qquad\Omega_Q=\bar\rho.
 \tag{34.8}
$$
从每个块的本征值是 $p_i$ 乘 $\rho_i$ 的本征值直接得到
$$
 S(\Omega_{XQ})=H(p)+\sum_i p_i S(\rho_i).
 \tag{34.9}
$$
因此 $\chi$ 可写作
$$
 \chi=S(\Omega_X)+S(\Omega_Q)-S(\Omega_{XQ}).
 \tag{34.10}
$$
从联合块矩阵代数看，它是标签与矩阵因子的互信息。另一种差值
$$
 S(\Omega_{XQ})-S(\Omega_Q)=H(p)-\chi
$$
是这里标签的条件熵；由定理34.3可知它非负，且为零恰在分量支撑两两正交时成立。不要把这一结论无条件推广为任意非块对角双体态的条件熵必非负，因为证明真正用了正权混合的矩阵序结构。

## 34.5　两个纯态的显式比较

在二维空间取两个归一化纯态 $\rho_1=|u\rangle\langle u|$、$\rho_2=|v\rangle\langle v|$，混合权 $p,1-p$，令 $c=|\langle u,v\rangle|\in[0,1]$。给 $\bar\rho$ 求迹与平方迹：
$$
 \operatorname{tr}\bar\rho=1,\qquad
 \operatorname{tr}\bar\rho^2=p^2+(1-p)^2+2p(1-p)c^2.
$$
两个排序特征值之积即行列式
$(1-\operatorname{tr}\bar\rho^2)/2=p(1-p)(1-c^2)$，
所以
$$
 \lambda_\pm=\frac{1\pm
       \sqrt{1-4p(1-p)(1-c^2)}}2.
 \tag{34.11}
$$
纯态自身熵零，因此 $\chi=S(\bar\rho)=h(\lambda_-)$，其中 $h(t)=-t\log t-(1-t)\log(1-t)$。当 $c=1$，两个投影相同，$\lambda_-=0$，取下界零；当 $c=0$，两态正交，特征值为 $p,1-p$（顺序可能交换），取上界 $h(p)$。对 $0<p<1$、$0<c<1$，两态不同而又不正交，定理34.3说明 $0<\chi<h(p)$。这给出关于态重叠的明确中间行为。

下一章从有限块矩阵与相对熵单调性出发，说明这一混合熵缺口如何限制任意有限测量中得到的标签互信息，并给与态间距离相连的定量界。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　分量支撑。** 若 $\rho_1=\operatorname{diag}(1,0)$、$\rho_2=\operatorname{diag}(0,1)$，且权均为 $1/2$，直接写 $\bar\rho$，计算 $S(\bar\rho),\chi,H(p)$，给取等类型。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　三个标签但仅两个不同分量。** 对权 $1/3,1/3,1/3$，前两分量均为 $|0\rangle\langle0|$，第三分量为 $|1\rangle\langle1|$。求 $\chi$，并说明为何不达到 $H(p)$。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　秩亏参考的对数迹。** 取 $R=\operatorname{diag}(1,0)$，$a=1/3$、$B=\operatorname{diag}(1/3,2/3)$。核对引理34.2中的对数迹差，并说明 (34.5) 成立。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　两个非正交纯态。** 取等权 $p=1/2$，重叠 $c=1/2$。用 (34.11) 求两个特征值，写出 $\chi$，比较它与零及 $\log2$。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　混合熵缺口的消失。** 若某一有限状态混合满足 $\chi=0$，利用 (34.3) 与矩阵 Pinsker 不等式给出各分量必相同的证明；若其中某个权重为零，是否能对该分量也作同样断言？

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
