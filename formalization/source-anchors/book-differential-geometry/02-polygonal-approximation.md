# #h-ed7e9dbf500d75b8 正则与非正则曲线的折线逼近

命题 #h-a3fb842247555771（折线对弧长的逼近）：设曲线 $\gamma$ 为 $C^1$，$[a,b]\subset I$ 且 $a<b$。任取严格递增分割 $P: a=t_0<t_1<\cdots<t_m=b$，记 $\ell(P)=\sum_{i=1}^m\|\gamma(t_i)-\gamma(t_{i-1})\|$。则 $L_\gamma[a,b]=\sup_P\ell(P)$。而且对于任意容许误差 $\varepsilon>0$ 存在 $\delta>0$，所有小段长度均小于 $\delta$ 的分割 $P$ 满足 $0\le L_\gamma[a,b]-\ell(P)<\varepsilon$。这等价于对最长小段趋于零的分割取弦长和，必趋于弧长。
