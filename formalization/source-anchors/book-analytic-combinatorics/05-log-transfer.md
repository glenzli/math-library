# #h-90d730e4416edc89 实幂和一个对数的解析模型及单点传递的反例

命题 #h-44189ffef1ea6fef（命题 52.1，幂及带一个对数的模型）：实际复解析 germ $(1-z)^\alpha$ 及 $(1-z)^\alpha\operatorname{Log}(1-z)$ 的 Taylor 系数分别为 $a_n(\alpha)$ 与参数导数 $a'_n(\alpha)$。若 $\alpha\notin\mathbb Z_{\ge0}$，则 $a_n=n^{-\alpha-1}(1+O(n^{-1}))/\Gamma(-\alpha)$，且 $a'_n=-n^{-\alpha-1}\log n/\Gamma(-\alpha)+O(n^{-\alpha-1})$；对所有自然 $m$ 及 $n>m$，幂系数为零，对数模型系数为 $(-1)^{m+1}m!/[n(n-1)\cdots(n-m)]$。

习题 #h-321d2306f6380c09（练习 52.2）：计算线性整数幂的对数模型及半次幂的对数模型。

解答 #h-b136af1d8e8c68cc（对应 @h-321d2306f6380c09）：$[z^n](1-z)\operatorname{Log}(1-z)=1/[n(n-1)]=-1/n+1/(n-1)$（$n\ge2$），而 $[z^n](1-z)^{1/2}\operatorname{Log}(1-z)=n^{-3/2}\log n/(2\sqrt\pi)+O(n^{-3/2})$。整数参数求导时仅留下唯一零因子的导数；非整数模型乘以一个调和量级的和。

习题 #h-dc69aad36fe80ecf（练习 52.3）：对 $F(z)=\sqrt{1-z}+(1-z)^2/(1+z)$，核验单点传递假设何处失败，并给出真正首层系数和误差。

解答 #h-66993a7fd64001db（对应 @h-dc69aad36fe80ecf）：在 $1$ 附近真有 $F(z)=\sqrt{1-z}+O(|1-z|^2)$，然而在 $-1$ 处甚至不能作连续延拓；该点属于每个给定 $R_*>1$、$0<\theta<\pi/2$ 的单点 $\Delta$ 域。多项式除法给出 $F(z)=\sqrt{1-z}+z-3+4/(1+z)$，故真实 Taylor 系数为 $4(-1)^n-n^{-3/2}/(2\sqrt\pi)+O(n^{-5/2})$，首层来自被局部估计遗漏的极点。
