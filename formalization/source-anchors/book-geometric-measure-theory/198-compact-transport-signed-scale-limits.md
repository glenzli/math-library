# #h-b33f1f7bef03420e 带符号测度平坦范数的尺度极限

习题 #h-a7ea86fa95e39e4c（实际平坦范数的两个尺度极限）：对固定紧支带符号测度 $T$，证明 $\lambda\downarrow0$ 时 $\mathcal F_\lambda(T)$ 趋向 $|T(\mathbb R^d)|$，而 $\lambda\to\infty$ 时趋向 $\mathbf M(T)$。后一个下界可用 Jordan 正负支集中彼此分离的两个紧近似集合来构造测试函数。

解答 #h-eb3b5bbe523a903c（对应 @h-a7ea86fa95e39e4c）：令 $T=T^+-T^-$ 为 Jordan 分解，总质量分别为 $A,B$，共同支集直径至多 $D$。每个部分耦合至多搬 $m=\min(A,B)$，故其剩余费用至少 $|A-B|$；若两份质量都非零，用缩放的乘积测度 $(m/(AB))T^+\otimes T^-$ 作计划，便运满 $m$，运输费至多 $\lambda Dm$。若某一边质量为零，本来就只能不搬。所以 $\lambda\downarrow0$ 时范数夹在 $|A-B|$ 与 $|A-B|+\lambda Dm$ 之间，得到首个极限。

另一端总有 $\mathcal F_\lambda(T)\le\mathbf M(T)$。对任意 $\eta>0$，在正负测度互不相交的承载集中用内正则性各取紧子集 $K_+,K_-$，正负未取质量各少于 $\eta$。两集合若非空，距离 $\delta>0$，可取
$$
\varphi(x)=\max\bigl(-1,\ 1-2\,\operatorname{dist}(x,K_+)/\delta\bigr).
$$
它在 $K_+$ 上为一、在 $K_-$ 上为负一，且当 $\lambda\ge2/\delta$ 时合法，因此给下界 $A+B-4\eta$，其中每份遗漏质量导致的最坏损失是其两倍。若某集合为空，用另一方的常符号函数即可得到同样的下界。让 $\eta\downarrow0$ 得第二个极限。
